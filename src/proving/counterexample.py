"""
When no agent proves a cut, an agent looks for a COUNTEREXAMPLE (user, 30 Nov 2026), and every
instance it proposes is checked here, never trusted.

The agent works in lean/work/<problem>_<label>_cex/ with:
    cut.py, model.py    the cut and the problem's create_model, to read;
    instances.json      written by the agent: a list of {"name": ..., "args": {...}}, the
                        create_model arguments of small instances (dict keys as "(1, 2)" or "3",
                        pairs as [1, 2]), the format of `example_instance`;
    try.sh              its only command: checks instances.json with the counterexample search
                        (proving/falsify.py, Gurobi) and prints, per instance, REFUTED (the cut
                        removes every optimum), SAFE_NOT_VALID (it removes a feasible point that
                        is not optimal) or NO_COUNTEREXAMPLE, with the point and the row.
Every instance file it tries is kept (tried.jsonl). At the end, all of them are checked again
here: the result is the strongest verdict found, with its instance and point, and the Lean
assumptions that instance breaks (a counterexample outside them refutes the Python cut on such
data, not the Lean statement).
    python -m proving.counterexample --try <folder>      (what try.sh runs, from src/)
"""
import argparse
import ast
import glob
import json
import os
import signal
import stat
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional

import yaml

from llm.claude_code import claude
from proving.falsify import NO_COUNTEREXAMPLE, REFUTED, SAFE_NOT_VALID, _serializable, falsify, tiny_instances
from proving.problems import LEAN_PROBLEMS
from proving.prover import PROMPTS_FILE, fill
from utils import parameters

CEX_DIR_SUFFIX: str = "_cex"
INSTANCES_FILE: str = "instances.json"
TRIED_FILE: str = "tried.jsonl"
OUTPUT_FILE: str = "agent_output.jsonl"
CEX_MINUTES: float = 20
DENIED: List[str] = ["Read(**/*.env)", "Read(**/*.lic)", "Read(**/license_keys.txt)", "WebFetch", "WebSearch"]
RANK: Dict[str, int] = {NO_COUNTEREXAMPLE: 0, SAFE_NOT_VALID: 1, REFUTED: 2}


def decode(value: Any) -> Any:
    """JSON -> create_model arguments: dict keys "(1, 2)" / "3" back to tuples / ints, lists of
    lists to lists of tuples (edge and arc lists; a JSSP row as a tuple indexes the same)."""
    if isinstance(value, dict):
        out: Dict[Any, Any] = {}
        for key, item in value.items():
            try:
                parsed: Any = ast.literal_eval(key) if isinstance(key, str) else key
            except (ValueError, SyntaxError):
                parsed = key
            out[tuple(parsed) if isinstance(parsed, list) else parsed] = decode(item)
        return out
    if isinstance(value, list):
        return [tuple(decode(v)) if isinstance(v, list) else decode(v) for v in value]
    return value


def example_instance(problem: str) -> str:
    """A tiny instance of the problem, in the JSON format the agent writes."""
    instance: Dict[str, Any] = tiny_instances(problem, 1)[0]
    return json.dumps([{"name": instance["name"], "args": _serializable(instance["args"])}], indent=None)


def check(problem: str, code: str, instances: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    """The counterexample search on each proposed instance: one row per instance."""
    rows: List[Dict[str, Any]] = []
    for k, raw in enumerate(instances):
        name: str = str(raw.get("name") or f"agent_{k}")
        try:
            args: Dict[str, Any] = decode(raw["args"])
            verdict = falsify(problem, code, [{"name": name, "args": args}])
            broken: List[str] = LEAN_PROBLEMS[problem].assumptions(args) if problem in LEAN_PROBLEMS else []
        except Exception as error:  # a malformed instance: say why, go on
            rows.append({"name": name, "verdict": "ERROR", "error": f"{type(error).__name__}: {error}"[:500]})
            continue
        found = verdict.counterexample or verdict.not_valid_example
        rows.append({"name": name, "verdict": verdict.verdict if verdict.verdict in RANK else "ERROR",
                     "error": verdict.error, "broken_assumptions": broken, "args": raw["args"],
                     "counterexample": None if found is None else {
                         "kind": found.kind, "row": found.row, "violation": found.violation,
                         "point": found.point, "base_optimum": found.base_optimum,
                         "cut_optimum": found.cut_optimum}})
    return rows


def best(rows: List[Dict[str, Any]]) -> Dict[str, Any]:
    """The strongest verdict, preferring an instance within the Lean assumptions."""
    scored = [r for r in rows if r.get("verdict") in RANK]
    if not scored:
        return {"verdict": NO_COUNTEREXAMPLE, "instances_checked": 0}
    top = max(scored, key=lambda r: (RANK[r["verdict"]], not r.get("broken_assumptions")))
    return {**top, "instances_checked": len(scored)}


def try_folder(folder: str) -> List[Dict[str, Any]]:
    """What try.sh runs: check <folder>/instances.json, keep it in tried.jsonl, print the verdicts."""
    with open(os.path.join(folder, "meta.json")) as f:
        meta: Dict[str, Any] = json.load(f)
    with open(os.path.join(folder, "cut.py")) as f:
        code: str = f.read()
    with open(os.path.join(folder, INSTANCES_FILE)) as f:
        instances: List[Dict[str, Any]] = json.load(f)
    if isinstance(instances, dict):
        instances = [instances]
    with open(os.path.join(folder, TRIED_FILE), "a") as f:
        for instance in instances:
            f.write(json.dumps(instance) + "\n")
    rows: List[Dict[str, Any]] = check(meta["problem"], code, instances)
    for row in rows:
        line: str = f"{row['name']}: {row['verdict']}"
        if row.get("error"):
            line += f" ({row['error']})"
        if row.get("counterexample"):
            ce = row["counterexample"]
            line += (f"\n  row violated: {ce['row'][:400]}\n  point (nonzero values): "
                     f"{json.dumps(ce['point'])[:1500]}\n  optimum without / with the cut: "
                     f"{ce['base_optimum']} / {ce['cut_optimum']}")
        if row.get("broken_assumptions"):
            line += f"\n  outside the Lean model's assumptions: {row['broken_assumptions']}"
        print(line)
    return rows


class CounterexampleAgent:
    """A Claude Code agent searching instances that break a cut; `run` returns the checked result."""

    def __init__(self, problem: str, label: str, model: str = "opus", minutes: float = CEX_MINUTES,
                 lean_dir: str = parameters.LEAN_DIR, prompts_dir: str = parameters.PROMPTS_DIR) -> None:
        self.problem: str = problem
        self.model: str = model
        self.minutes: float = minutes
        self.folder: str = os.path.join(lean_dir, "work", f"{problem}_{label}{CEX_DIR_SUFFIX}")
        with open(os.path.join(prompts_dir, PROMPTS_FILE)) as f:
            self.template: str = yaml.safe_load(f)["counterexample_task"]

    def setup(self, idea: str, code: str, model_code: str, claim: str, known: str) -> str:
        os.makedirs(self.folder, exist_ok=True)
        with open(os.path.join(self.folder, "cut.py"), "w") as f:
            f.write(code)
        with open(os.path.join(self.folder, "model.py"), "w") as f:
            f.write(model_code)
        with open(os.path.join(self.folder, "meta.json"), "w") as f:
            json.dump({"problem": self.problem}, f)
        script: str = os.path.join(self.folder, "try.sh")
        src: str = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        with open(script, "w") as f:
            f.write(f"#!/bin/bash\ncd {json.dumps(src)} || exit 1\n"
                    f"exec {json.dumps(sys.executable)} -m proving.counterexample --try {json.dumps(self.folder)}\n")
        os.chmod(script, os.stat(script).st_mode | stat.S_IXUSR)
        task: str = fill(self.template, problem_name=self.problem.upper(), idea=idea, code=code, model_code=model_code,
                         claim=claim, known=known, instance_example=example_instance(self.problem))
        with open(os.path.join(self.folder, "task.md"), "w") as f:
            f.write(task)
        return task

    def run(self, idea: str, code: str, model_code: str, claim: str = "valid", known: str = "") -> Dict[str, Any]:
        """Start the agent (at most `minutes`), then check again every instance it tried."""
        task: str = self.setup(idea, code, model_code, claim, known)
        tried_path: str = os.path.join(self.folder, TRIED_FILE)
        if os.path.exists(tried_path):
            os.remove(tried_path)
        script: str = os.path.join(self.folder, "try.sh")
        line: List[str] = [claude() or "claude", "-p", "--model", self.model, "--output-format", "stream-json",
                           "--verbose", "--permission-mode", "acceptEdits", "--allowedTools", "Read", "Edit",
                           "Write", "Glob", "Grep", "Bash(./try.sh)", f"Bash({script})",
                           "--disallowedTools", *DENIED, "--no-session-persistence"]
        start: float = time.time()
        with open(os.path.join(self.folder, OUTPUT_FILE), "w") as output:
            process = subprocess.Popen(line, cwd=self.folder, stdin=subprocess.PIPE, stdout=output,
                                       stderr=subprocess.STDOUT, text=True, start_new_session=True)
            try:
                process.communicate(task, timeout=self.minutes * 60)
                stopped: str = f"the agent ended with code {process.returncode}"
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.communicate()
                stopped = f"the agent was stopped after {self.minutes:g} minutes"
        tried: List[Dict[str, Any]] = []
        if os.path.exists(tried_path):
            with open(tried_path) as f:
                tried = [json.loads(line) for line in f if line.strip()]
        result: Dict[str, Any] = best(check(self.problem, code, tried)) if tried else {
            "verdict": NO_COUNTEREXAMPLE, "instances_checked": 0}
        result.update(model=self.model, seconds=round(time.time() - start), stopped=stopped,
                      folder=os.path.relpath(self.folder, parameters.PROJECT_ROOT))
        return result


def degenerate(cex: Dict[str, Any], problem: str) -> bool:
    """Is this counterexample an instance without a real problem in it: a 1x1 grid (IMO6, nothing to
    tile) or a single reserve (Corridor, nothing to connect; our instances have 2 or 3)? The cut is then false as stated for every size, but the
    instance says nothing about the sizes solved, so it must not count against other cuts."""
    args: Dict[str, Any] = cex.get("args") or {}
    return (problem == "imo6" and args.get("N", 2) < 2) or (problem == "corridor" and len(set(args.get("reserves", "ab"))) < 2)


def agent_instances(runs_dir: str = parameters.RUNS_DIR) -> Dict[str, List[Dict[str, Any]]]:
    """problem -> the instances on which an agent found a checked counterexample (lean.json "cex"),
    degenerate ones left out."""
    found: Dict[str, List[Dict[str, Any]]] = {}
    for path in sorted(glob.glob(os.path.join(runs_dir, "*", "lean.json"))):
        try:
            entry: Dict[str, Any] = json.load(open(path))
        except (OSError, ValueError):
            continue
        cex: Dict[str, Any] = entry.get("cex") or {}
        if cex.get("verdict") in (REFUTED, SAFE_NOT_VALID) and cex.get("args") and not degenerate(cex, entry["problem"]):
            instance = {"name": f"agent_{entry.get('run', '')}_{cex.get('name', '')}", "args": cex["args"]}
            if instance["args"] not in [i["args"] for i in found.get(entry["problem"], [])]:
                found.setdefault(entry["problem"], []).append(instance)
    return found


def recheck(runs_dir: str = parameters.RUNS_DIR) -> int:
    """Every stored cut (runs/falsify/i4_*.jsonl) checked again on the instances where an agent found
    a counterexample for its problem; a STRONGER verdict is appended to
    runs/falsify/i4_zz_agent_instances.jsonl (read last, so it wins). Returns how many cuts changed."""
    instances: Dict[str, List[Dict[str, Any]]] = agent_instances(runs_dir)
    latest: Dict[str, Dict[str, Any]] = {}
    for path in sorted(glob.glob(os.path.join(runs_dir, "falsify", "i4_*.jsonl"))):
        with open(path) as f:
            for line in f:
                if line.strip():
                    row = json.loads(line)
                    latest[row["cut"]] = row
    out_path: str = os.path.join(runs_dir, "falsify", "i4_zz_agent_instances.jsonl")
    changed: int = 0
    with open(out_path, "a") as out:
        for label, row in latest.items():
            pool = instances.get(row["problem"])
            if not pool or row.get("verdict") == REFUTED:
                continue
            found = best(check(row["problem"], row["code"], pool))
            if RANK.get(found["verdict"], 0) > RANK.get(row.get("verdict"), 0):
                ce = found.get("counterexample") or {}
                out.write(json.dumps({**{k: row[k] for k in ("problem", "cut", "code")}, "verdict": found["verdict"],
                                      "counterexample": {"instance": found.get("name"), "row": ce.get("row"),
                                                         "kind": ce.get("kind")},
                                      "source": "agent instance"}) + "\n")
                changed += 1
    return changed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Check the instances an agent proposed as counterexamples")
    parser.add_argument("--try", dest="folder", help="the agent's folder")
    parser.add_argument("--recheck", action="store_true",
                        help="check every stored cut on the instances where agents found counterexamples")
    arguments = parser.parse_args()
    if arguments.recheck:
        print(f"{recheck()} stored cuts get a stronger verdict")
    elif arguments.folder:
        try_folder(arguments.folder)
