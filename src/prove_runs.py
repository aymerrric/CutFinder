"""
The check at the end of every search (user, 30 Nov 2026): the winner of each finished run, GA or
not, goes through
  1. the counterexample search (proving/falsify.py): REFUTED, SAFE_NOT_VALID or NO_COUNTEREXAMPLE;
  2. when the problem has a Lean model (TSP, CWLP, JSSP) and the cut is not refuted, a Lean proof
     by a Claude Code agent (prove_cut.py --harness agent), the agents of --agent_models in turn
     (default: Sonnet, then Opus when Sonnet does not prove it). A cut the search shows not valid
     is given that counterexample and asked for `cut_safe` (it keeps an optimal solution) instead
     of `cut_valid`.
Results: runs/<run>/lean.json, one line per run in runs/proofs/prove_runs.jsonl, the proof folders
runs/proofs/<problem>/<run>_<model>_agent/. A code already settled (proved, refuted, or not proved
by every agent) is not proved again: runs/proofs/by_code.json, seeded with the earlier proofs.
When no agent proves it (not proved, claimed invalid, or no statement), a last agent looks for a
COUNTEREXAMPLE (user, 30 Nov): every instance it proposes is checked by the counterexample search
(proving/counterexample.py), so only a checked counterexample is recorded ("cex" in lean.json).
A subscription limit stops the batch without writing anything for that run: the next call goes on.

Needs Lean, so it runs on the Mac. `fleet.py report` (the fetch job, every 30 min) starts it in
the background after each fetch when night_plan.json has "lean_check": {"enabled": true, ...}.
Run from src/:
    python prove_runs.py --runs ../runs/<run> ...           # these runs (their winners)
    python prove_runs.py --new                              # every finished run without lean.json
    python prove_runs.py --new --dry_run                    # what it would do
The agents use the user's Claude subscription: --max_per_day caps the proofs started per day.

Proofs asked DURING a run (main.py --lean_every, evolution/lean_exchange.py): --requests answers each
runs/<run>/lean/request_<k>.json by verdict_<k>.json, before any finished run, with the first agent
of --agent_models only (and the counterexample agent when it claims the cut false); --after_verdict
is the command that sends the verdicts to the lab (fleet.py verdicts).
"""
import argparse
import contextlib
import fcntl
import glob
import hashlib
import json
import logging
import os
import shlex
import subprocess
import sys
import time
from typing import Any, Dict, Iterator, List, Optional

from evolution.individual import Individual
from evolution.lean_exchange import FOLDER, PROVED, REFUTED as REFUTED_VERDICT, UNPROVED, write_json
from evolution.population import Population
from llm.base import LLMError, QuotaExhausted
from proving import lean
from proving.agent import AGENT_MINUTES, OUTPUT_FILE
from proving.falsify import NO_COUNTEREXAMPLE, REFUTED, SAFE_NOT_VALID, falsify, tiny_instances
from proving.problems import LEAN_PROBLEMS
from utils import parameters

logger: logging.Logger = logging.getLogger(__name__)
LEAN_JSON: str = "lean.json"
CACHE_FILE: str = os.path.join(parameters.PROOFS_DIR, "by_code.json")
LOG_FILE: str = os.path.join(parameters.PROOFS_DIR, "prove_runs.jsonl")
LOCK_FILE: str = os.path.join(parameters.PROOFS_DIR, "prove_runs.lock")
LIMIT_WORDS = ("hit your", "usage limit", "usage_limit", "rate_limit_error", "limit reached", "resets ")

# lean.json "lean" values
PROVED_VALID, PROVED_SAFE = "proved_valid", "proved_safe"
NOT_PROVED, NO_STATEMENT, CLAIMED_INVALID = "not_proved", "no_statement", "claimed_invalid"
SKIPPED_REFUTED, NO_LEAN_MODEL = "skipped_refuted", "no_lean_model"


class Stop(Exception):
    """The subscription limit, or the day's cap: stop the batch, try again later."""


def code_key(problem: str, code: str) -> str:
    return f"{problem}:{hashlib.sha1(code.strip().encode()).hexdigest()}"


def load_cache() -> Dict[str, Dict[str, Any]]:
    """code key -> settled result. Earlier proofs (runs/proofs/<problem>/*/result.json) are
    added when proved, so a seed cut or a cut already proved is never proved twice."""
    cache: Dict[str, Dict[str, Any]] = {}
    for path in glob.glob(os.path.join(parameters.PROOFS_DIR, "*", "*", "result.json")):
        try:
            result: Dict[str, Any] = json.load(open(path))
        except (OSError, ValueError):
            continue
        if result.get("status") == "proved" and result.get("code"):
            problem: str = path.split(os.sep)[-3]
            cache[code_key(problem, result["code"])] = {
                "lean": PROVED_SAFE if result.get("claim") == "safe" else PROVED_VALID,
                "proof_folder": os.path.relpath(os.path.dirname(path), parameters.RUNS_DIR), "from": "earlier proof"}
    if os.path.exists(CACHE_FILE):
        with open(CACHE_FILE) as f:
            cache.update(json.load(f))
    return cache


def save_cache(cache: Dict[str, Dict[str, Any]]) -> None:
    os.makedirs(os.path.dirname(CACHE_FILE), exist_ok=True)
    with open(CACHE_FILE + ".tmp", "w") as f:
        json.dump(cache, f, indent=1)
    os.replace(CACHE_FILE + ".tmp", CACHE_FILE)


def checked(run: str) -> bool:
    """Has the run a lean.json that is still up to date? Checked again: a run recorded as "no Lean
    model" once its problem has one (MCND, GISP, IMO6, Corridor since 30 Nov), and a failed proof
    that had no counterexample search yet."""
    path: str = os.path.join(run, LEAN_JSON)
    if not os.path.exists(path):
        return False
    try:
        entry: Dict[str, Any] = json.load(open(path))
    except (OSError, ValueError):
        return False
    if entry.get("lean") == NO_LEAN_MODEL and entry.get("problem") in LEAN_PROBLEMS:
        return False
    return not (entry.get("lean") in (NOT_PROVED, CLAIMED_INVALID, NO_STATEMENT) and "cex" not in entry)


def finished_runs(since: str) -> List[str]:
    """Run folders whose status is finished, named on or after `since` (YYYYMMDD), not yet checked."""
    out: List[str] = []
    for status_file in sorted(glob.glob(os.path.join(parameters.RUNS_DIR, "*", "status.json"))):
        run: str = os.path.dirname(status_file)
        name: str = os.path.basename(run)
        parts: List[str] = name.split("_")
        if "invalid" in name or len(parts) < 3 or not parts[-2].isdigit() or parts[-2] < since:
            continue
        if checked(run) or not os.path.exists(os.path.join(run, "population.json")):
            continue
        try:
            if json.load(open(status_file)).get("state") == "finished":
                out.append(run)
        except (OSError, ValueError):
            continue
    return out


def proofs_today() -> int:
    """Agent proofs started today (prove_runs.jsonl)."""
    if not os.path.exists(LOG_FILE):
        return 0
    today: str = time.strftime("%Y-%m-%d")
    count: int = 0
    with open(LOG_FILE) as f:
        for line in f:
            with contextlib.suppress(ValueError):
                row: Dict[str, Any] = json.loads(line)
                if row.get("time", "").startswith(today):
                    count += row["agent_runs"] if "agent_runs" in row else (
                        len(row.get("attempts", [])) + (1 if row.get("cex") else 0))
    return count


def limit_hit(folder: str) -> bool:
    """Did the agent stop on the subscription limit? (claude -p ends without an exception)."""
    return limit_hit_file(os.path.join(folder, OUTPUT_FILE))


def limit_hit_file(path: str) -> bool:
    if not os.path.exists(path):
        return False
    with open(path, errors="replace") as f:
        tail: str = f.read()[-4000:].lower()
    return any(word in tail for word in LIMIT_WORDS)


def safe_hint(counterexample: Optional[Dict[str, Any]]) -> str:
    row: str = (counterexample or {}).get("row", "?")
    instance: str = (counterexample or {}).get("instance", "?")
    return ("\n\nNote from a counterexample search: this cut removes a feasible point (instance "
            f"{instance}, row `{row[:300]}`), so it is NOT valid. Do not try `cut_valid`: prove "
            "`theorem cut_safe : formulation.SafeCut Cut` (the cut keeps at least one optimal solution).")


def prove(problem: str, run_name: str, idea: str, code: str, model: str, minutes: float) -> Dict[str, Any]:
    """One agent proof of the winner (prove_cut.py); its outcome as a lean.json attempt."""
    import prove_cut  # Lean and the LLM clients: only when a proof is asked
    folder_label: str = f"{run_name}_{model}_agent"
    out: str = os.path.join(parameters.PROOFS_DIR, problem, folder_label)
    os.makedirs(out, exist_ok=True)
    cut_file: str = os.path.join(out, "cut.py")
    with open(cut_file, "w") as f:
        f.write(code)
    args = prove_cut.parse_args([
        "--problem_name", problem, "--cut_file", cut_file, "--idea", idea, "--label", folder_label,
        "--llm_backend", "claude_code", "--model_name", model, "--harness", "agent", "--agent_model", model,
        "--agent_minutes", str(minutes)])
    start: float = time.time()
    try:
        result = prove_cut.run(args)
    except QuotaExhausted as error:  # the statement or judge call hit the limit
        raise Stop(f"{model}: {error}")
    except LLMError as error:  # no answer at all (network down, claude failing): try again later
        raise Stop(f"{model}: the LLM did not answer ({str(error)[:200]})")
    if not result.proved and limit_hit(out):
        raise Stop(f"{model}: the agent stopped on the subscription limit ({result.reason[:200]})")
    status: str = ((PROVED_SAFE if result.claim == "safe" else PROVED_VALID) if result.proved
                   else {"no_statement": NO_STATEMENT, "claimed_invalid": CLAIMED_INVALID}.get(result.status, NOT_PROVED))
    return {"model": model, "lean": status, "reason": result.reason[:500], "seconds": round(time.time() - start),
            "proof_folder": os.path.relpath(out, parameters.RUNS_DIR)}


def seek_counterexample(problem: str, run_name: str, idea: str, code: str, model: str, minutes: float,
                        falsify_verdict: str, counterexample: Optional[Dict[str, Any]]) -> Dict[str, Any]:
    """No agent proved the cut: an agent proposes instances, each checked by the counterexample
    search (proving/counterexample.py). The result's verdict comes from that check only."""
    import inspect
    from problems import PROBLEMS
    from proving.counterexample import OUTPUT_FILE as CEX_OUTPUT, CounterexampleAgent
    claim: str = "safe" if falsify_verdict == SAFE_NOT_VALID else "valid"
    known: str = ""
    if falsify_verdict == SAFE_NOT_VALID and counterexample:
        known = (f"Already known: it is NOT valid (instance {counterexample.get('instance')}, row "
                 f"`{str(counterexample.get('row'))[:300]}`). Look for a REFUTED instance.")
    agent = CounterexampleAgent(problem, f"{run_name}_{model}", model=model, minutes=minutes)
    result: Dict[str, Any] = agent.run(idea, code, inspect.getsource(PROBLEMS[problem].base), claim, known)
    if result.get("instances_checked", 0) == 0 and limit_hit_file(os.path.join(agent.folder, CEX_OUTPUT)):
        raise Stop(f"{model}: the counterexample agent stopped on the subscription limit")
    if result.get("verdict") == NO_COUNTEREXAMPLE:
        result.pop("args", None)
    return result


def check_run(run: str, cache: Dict[str, Dict[str, Any]], instances: Dict[str, list], models: List[str],
              minutes: float, budget: List[int], dry_run: bool = False, cex_model: Optional[str] = "opus",
              cex_minutes: float = 20, request: Optional[Dict[str, Any]] = None) -> Optional[Dict[str, Any]]:
    """The check of one run's winner; writes <run>/lean.json. With `request` (a request_<k>.json), the
    check of that cut instead: nothing written in the run. On Stop (cap or subscription limit)
    nothing is written there, but the agent runs already done are kept (cache, marked partial) and
    logged, so they count against the day's cap and are not redone."""
    name: str = os.path.basename(run.rstrip("/")) + (f"_{request['label']}" if request else "")
    started: List[int] = [budget[0]]
    try:
        return _check_run(run, name, cache, instances, models, minutes, budget, dry_run, cex_model, cex_minutes,
                          started, request)
    except Stop:
        if not dry_run and started[0] > budget[0]:
            with open(LOG_FILE, "a") as f:
                f.write(json.dumps({"run": name, "partial": True, "agent_runs": started[0] - budget[0],
                                    "time": time.strftime("%Y-%m-%d %H:%M:%S")}) + "\n")
        raise


def _check_run(run: str, name: str, cache: Dict[str, Dict[str, Any]], instances: Dict[str, list],
               models: List[str], minutes: float, budget: List[int], dry_run: bool, cex_model: Optional[str],
               cex_minutes: float, started: List[int], request: Optional[Dict[str, Any]] = None) -> Optional[Dict[str, Any]]:
    problem: str = name.split("_")[0]
    best = (Individual(idea=request["idea"], code=request["code"], fitness=request["fitness"],
                       generator=request["generator"]) if request
            else Population.load(os.path.join(run, "population.json")).best)
    if best is None or not best.code:
        return None
    key: str = code_key(problem, best.code)
    entry: Dict[str, Any] = {"run": name, "problem": problem, "code_key": key, "generator": best.generator,
                             "fitness": best.fitness, "time": time.strftime("%Y-%m-%d %H:%M:%S")}
    if problem not in instances:
        instances[problem] = tiny_instances(problem)
    verdict = falsify(problem, best.code, instances[problem])
    entry["falsify"] = verdict.verdict
    counterexample: Optional[Dict[str, Any]] = (verdict.to_dict().get("counterexample")
                                                or verdict.to_dict().get("not_valid_example"))
    if counterexample:
        entry["counterexample"] = {k: counterexample.get(k) for k in ("instance", "kind", "row", "violation")}
    entry["attempts"] = []
    if key in cache and not cache[key].get("partial"):
        entry.update({k: v for k, v in cache[key].items() if k != "attempts"}, cached=True)
    elif verdict.verdict == REFUTED:
        entry["lean"] = SKIPPED_REFUTED
    elif problem not in LEAN_PROBLEMS:
        entry["lean"] = NO_LEAN_MODEL
    elif dry_run:
        entry["lean"] = f"would prove ({'safe' if verdict.verdict == SAFE_NOT_VALID else 'valid'}) with {models}"
    else:
        idea: str = (best.idea or "(see the comments of the code)") + (
            safe_hint(counterexample) if verdict.verdict == SAFE_NOT_VALID else "")
        entry["attempts"] = list(cache.get(key, {}).get("attempts", []))  # from a run stopped by the cap
        for attempt in entry["attempts"]:
            entry.update(lean=attempt["lean"], proof_folder=attempt["proof_folder"], prover=attempt["model"])
        tried = {a["model"] for a in entry["attempts"]}
        for model in models:
            if entry.get("lean") in (PROVED_VALID, PROVED_SAFE, NO_STATEMENT, CLAIMED_INVALID):
                break  # claimed invalid: the counterexample agent checks the claim, cheaper than another prover
            if model in tried:
                continue
            if budget[0] <= 0:
                raise Stop("the day's cap of agent proofs is reached (--max_per_day)")
            budget[0] -= 1
            attempt: Dict[str, Any] = prove(problem, name, idea, best.code, model, minutes)
            entry["attempts"].append(attempt)
            entry.update(lean=attempt["lean"], proof_folder=attempt["proof_folder"], prover=model)
            cache[key] = {"partial": True, "attempts": entry["attempts"]}
            save_cache(cache)
        if not request or entry["lean"] in (PROVED_VALID, PROVED_SAFE):  # else partial: if this cut
            cache[key] = {k: entry[k] for k in ("lean", "proof_folder", "prover") if k in entry}
            save_cache(cache)  # wins, the end-of-run check goes on with the other agents
    if (not dry_run and cex_model and entry.get("lean") in ((CLAIMED_INVALID,) if request else (NOT_PROVED, CLAIMED_INVALID, NO_STATEMENT))
            and "cex" not in entry):  # no proof: look for a counterexample (also for proofs failed earlier)
        if budget[0] <= 0:
            raise Stop("the day's cap of agent proofs is reached (--max_per_day)")
        budget[0] -= 1
        entry["cex"] = seek_counterexample(problem, name, best.idea or "", best.code, cex_model, cex_minutes,
                                           verdict.verdict, counterexample)
        cache[key] = {**cache.get(key, {}), "cex": entry["cex"]}
        save_cache(cache)
    if not dry_run:
        entry["agent_runs"] = started[0] - budget[0]
        if not request:
            with open(os.path.join(run, LEAN_JSON), "w") as f:
                json.dump(entry, f, indent=1)
        with open(LOG_FILE, "a") as f:
            f.write(json.dumps(entry) + "\n")
    print(f"{name}: falsify {entry['falsify']}, Lean {entry.get('lean')}"
          + (f" ({entry['prover']})" if entry.get("prover") else "") + (" [cached]" if entry.get("cached") else "")
          + (f", counterexample search {entry['cex'].get('verdict')}" if entry.get("cex") else ""),
          flush=True)
    return entry


def pending_requests() -> List[str]:
    """The request files of the runs that have no verdict yet, oldest first."""
    found: List[str] = glob.glob(os.path.join(parameters.RUNS_DIR, "*", FOLDER, "request_*.json"))
    return sorted((p for p in found if not os.path.exists(p.replace("request_", "verdict_"))), key=os.path.getmtime)


def answer(path: str, cache: Dict[str, Dict[str, Any]], instances: Dict[str, list], args: argparse.Namespace,
           budget: List[int]) -> Dict[str, Any]:
    """Check the cut of a request file and write its verdict next to it. Raises Stop like check_run."""
    with open(path) as f:
        request: Dict[str, Any] = json.load(f)
    request["label"] = os.path.basename(path)[:-len(".json")].replace("_", "")
    entry: Dict[str, Any] = check_run(os.path.dirname(os.path.dirname(path)), cache, instances, args.agent_models[:1],
                                      args.agent_minutes, budget, False, args.cex_model or None, args.cex_minutes,
                                      request) or {}
    cex: Dict[str, Any] = entry.get("cex") or {}
    # a counterexample outside the assumptions of the Lean model says nothing about our instances
    refuted: bool = entry.get("falsify") == REFUTED or (
        cex.get("verdict") == REFUTED and not cex.get("broken_assumptions"))
    verdict: Dict[str, Any] = {
        "code": request["code"], "lean": entry.get("lean"), "falsify": entry.get("falsify"),
        "verdict": REFUTED_VERDICT if refuted
        else PROVED if entry.get("lean") in (PROVED_VALID, PROVED_SAFE) else UNPROVED}
    if refuted and cex.get("args"):
        verdict["instance"] = {"name": f"agent_{cex.get('name', '')}", "args": cex["args"]}
    write_json(path.replace("request_", "verdict_"), verdict)
    if args.after_verdict:
        sent = subprocess.run(shlex.split(args.after_verdict), capture_output=True, text=True)
        print((sent.stdout + sent.stderr).strip(), flush=True)
    return entry


@contextlib.contextmanager
def single_instance() -> Iterator[bool]:
    """True when no other prove_runs is running (an exclusive lock on LOCK_FILE)."""
    os.makedirs(os.path.dirname(LOCK_FILE), exist_ok=True)
    with open(LOCK_FILE, "w") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            yield False
            return
        yield True


def parse_args(argv: Optional[List[str]] = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Counterexample search and Lean proof of each run's winner")
    parser.add_argument("--runs", nargs="*", default=[], help="run folders")
    parser.add_argument("--new", action="store_true", help="every finished run without lean.json")
    parser.add_argument("--since", default="20261121", help="--new: runs named on or after this day (YYYYMMDD)")
    parser.add_argument("--agent_models", nargs="+", default=["sonnet", "opus"],
                        help="Claude Code agents tried in turn until one proves the cut")
    parser.add_argument("--agent_minutes", type=float, default=AGENT_MINUTES)
    parser.add_argument("--max_per_day", type=int, default=20, help="agent proofs started per day at most")
    parser.add_argument("--cex_model", default="opus",
                        help="the agent that looks for a counterexample when no proof is found ('' = none)")
    parser.add_argument("--cex_minutes", type=float, default=20)
    parser.add_argument("--requests", action="store_true", help="answer the proof requests of the runs first")
    parser.add_argument("--after_verdict", default="", help="command run after each verdict (sends it to the lab)")
    parser.add_argument("--dry_run", action="store_true")
    parser.add_argument("--redo", action="store_true", help="check again the --runs that already have lean.json")
    return parser.parse_args(argv)


def main(args: argparse.Namespace) -> List[Dict[str, Any]]:
    runs: List[str] = [r.rstrip("/") for r in args.runs
                       if args.redo or not checked(r)]
    runs += [r for r in (finished_runs(args.since) if args.new else []) if r not in runs]
    done: List[Dict[str, Any]] = []
    with single_instance() as alone:
        if not alone:
            print("another prove_runs.py is running: nothing done but rebuilding proof_status.xlsx")
            if not args.dry_run:
                rebuild_status_file()
            return done
        reason: Optional[str] = lean.unavailable()
        if reason and not args.dry_run:
            print(f"no Lean here ({reason}): nothing done")
            return done
        cache: Dict[str, Dict[str, Any]] = load_cache()
        instances: Dict[str, list] = {}
        budget: List[int] = [max(0, args.max_per_day - proofs_today())]
        for run in [None, *runs]:  # the requests first, and again between two runs: a run waits for them
            try:
                while args.requests and not args.dry_run and pending_requests():
                    done.append(answer(pending_requests()[0], cache, instances, args, budget))
                if run is None:
                    continue
                entry = check_run(run, cache, instances, args.agent_models, args.agent_minutes, budget, args.dry_run,
                                  args.cex_model or None, args.cex_minutes)
            except Stop as stop:
                print(f"stopped before {os.path.basename(run or 'the requests')}: {stop}", flush=True)
                break
            if entry:
                done.append(entry)
                rebuild_status_file()
        if not args.dry_run:
            rebuild_status_file()
    return done


def rebuild_status_file() -> None:
    """proof_status.xlsx, the record of every cut's status (proof_status.py); never fails a batch."""
    try:
        import proof_status
        proof_status.build()
    except Exception as error:  # the record is a convenience
        print(f"proof_status.xlsx not rebuilt: {type(error).__name__}: {error}", flush=True)


if __name__ == "__main__":
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(name)s: %(message)s",
                        stream=sys.stdout)
    main(parse_args())
