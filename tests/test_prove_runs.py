"""prove_runs.py: the end-of-search check, with the counterexample search and the agent faked."""
import json
from pathlib import Path
from typing import Any, Dict

import pytest

import prove_runs
from evolution.individual import Individual
from evolution.population import Population
from proving.falsify import Counterexample, Verdict


def make_run(runs: Path, name: str, code: str, state: str = "finished") -> Path:
    run: Path = runs / name
    run.mkdir(parents=True)
    population = Population(size=1)
    population.set_generation([Individual(code=code, idea="an idea", fitness=20.0, generator="Exploratory")])
    population.save(str(run / "population.json"))
    (run / "status.json").write_text(json.dumps({"state": state}))
    return run


@pytest.fixture
def world(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Dict[str, Any]:
    """Runs and proofs in tmp_path; falsify answers from `verdicts`, the agent from `outcomes`."""
    proofs: Path = tmp_path / "runs" / "proofs"
    proofs.mkdir(parents=True)
    state: Dict[str, Any] = {"runs": tmp_path / "runs", "verdicts": {}, "outcomes": [], "asked": []}
    monkeypatch.setattr(prove_runs.parameters, "RUNS_DIR", str(state["runs"]))
    monkeypatch.setattr(prove_runs.parameters, "PROOFS_DIR", str(proofs))
    for name, file in (("CACHE_FILE", "by_code.json"), ("LOG_FILE", "prove_runs.jsonl"), ("LOCK_FILE", "x.lock")):
        monkeypatch.setattr(prove_runs, name, str(proofs / file))
    monkeypatch.setattr(prove_runs.lean, "unavailable", lambda *a: None)
    monkeypatch.setattr(prove_runs, "tiny_instances", lambda problem: [])

    def fake_falsify(problem: str, code: str, instances: list) -> Verdict:
        verdict: str = state["verdicts"].get(code, prove_runs.NO_COUNTEREXAMPLE)
        ce = Counterexample("tiny_1", {}, verdict, "x <= 0", 1.0, {}) if verdict != prove_runs.NO_COUNTEREXAMPLE else None
        return Verdict(verdict, counterexample=ce)

    def fake_prove(problem: str, run_name: str, idea: str, code: str, model: str, minutes: float) -> Dict[str, Any]:
        state["asked"].append((run_name, model, idea))
        outcome = state["outcomes"].pop(0)
        if outcome == "limit":
            raise prove_runs.Stop("limit")
        return {"model": model, "lean": outcome, "reason": "", "seconds": 1, "proof_folder": f"proofs/{run_name}"}

    def fake_seek(problem, run_name, idea, code, model, minutes, verdict, counterexample) -> Dict[str, Any]:
        state["cex"].append((run_name, model, verdict))
        return {"verdict": state.get("cex_verdict", prove_runs.NO_COUNTEREXAMPLE), "model": model}

    state["cex"] = []
    monkeypatch.setattr(prove_runs, "falsify", fake_falsify)
    monkeypatch.setattr(prove_runs, "prove", fake_prove)
    monkeypatch.setattr(prove_runs, "seek_counterexample", fake_seek)
    monkeypatch.setattr(prove_runs, "rebuild_status_file", lambda: None)  # tested in test_proof_status.py
    return state


def lean_of(run: Path) -> Dict[str, Any]:
    return json.loads((run / "lean.json").read_text())


def test_sonnet_then_opus_and_the_cache(world: Dict[str, Any]) -> None:
    a = make_run(world["runs"], "tsp_sonnet_host_20261125_000000", "cut A")
    b = make_run(world["runs"], "tsp_muse_host_20261126_000000", "cut A")  # the same code
    world["outcomes"] = [prove_runs.NOT_PROVED, prove_runs.PROVED_VALID]
    done = prove_runs.main(prove_runs.parse_args(["--new"]))
    assert [d["lean"] for d in done] == [prove_runs.PROVED_VALID, prove_runs.PROVED_VALID]
    assert [m for _, m, _ in world["asked"]] == ["sonnet", "opus"]  # b reused a's proof
    assert lean_of(b)["prover"] == "opus" and lean_of(a)["cached"]  # name order: tsp_muse_ first
    assert prove_runs.main(prove_runs.parse_args(["--new"])) == []  # both have lean.json now


def test_refuted_unmodelled_and_safe(world: Dict[str, Any]) -> None:
    refuted = make_run(world["runs"], "cwlp_qwen_host_20261125_000000", "bad")
    mcnd = make_run(world["runs"], "mclp_muse_host_20261125_000000", "linking")  # no Lean model
    safe = make_run(world["runs"], "jssp_qwen_host_20261125_000000", "bound")
    make_run(world["runs"], "jssp_qwen_host_20261125_000001", "unfinished", state="running")
    world["verdicts"] = {"bad": prove_runs.REFUTED, "linking": prove_runs.SAFE_NOT_VALID, "bound": prove_runs.SAFE_NOT_VALID}
    world["outcomes"] = [prove_runs.PROVED_SAFE]
    prove_runs.main(prove_runs.parse_args(["--new"]))
    assert lean_of(refuted)["lean"] == prove_runs.SKIPPED_REFUTED
    assert lean_of(mcnd)["lean"] == prove_runs.NO_LEAN_MODEL and lean_of(mcnd)["falsify"] == prove_runs.SAFE_NOT_VALID
    assert lean_of(safe)["lean"] == prove_runs.PROVED_SAFE
    assert len(world["asked"]) == 1 and "cut_safe" in world["asked"][0][2]  # told to prove safety


def test_a_limit_writes_nothing_and_the_cap(world: Dict[str, Any]) -> None:
    run = make_run(world["runs"], "tsp_opus_host_20261125_000000", "cut B")
    world["outcomes"] = ["limit"]
    prove_runs.main(prove_runs.parse_args(["--runs", str(run)]))
    assert not (run / "lean.json").exists()
    prove_runs.main(prove_runs.parse_args(["--runs", str(run), "--max_per_day", "0"]))
    assert not (run / "lean.json").exists() and len(world["asked"]) == 1


def test_named_runs_already_checked_are_skipped_unless_redo(world: Dict[str, Any]) -> None:
    run = make_run(world["runs"], "jssp_qwen_host_20261125_000000", "cut C")
    world["outcomes"] = [prove_runs.PROVED_VALID]
    assert len(prove_runs.main(prove_runs.parse_args(["--runs", str(run)]))) == 1
    assert prove_runs.main(prove_runs.parse_args(["--runs", str(run)])) == []
    assert prove_runs.main(prove_runs.parse_args(["--runs", str(run), "--redo"]))[0]["cached"]


def test_no_proof_then_a_counterexample_search(world: Dict[str, Any]) -> None:
    run = make_run(world["runs"], "tsp_qwen_host_20261125_000000", "cut D")
    world["outcomes"] = [prove_runs.NOT_PROVED, prove_runs.CLAIMED_INVALID]
    world["cex_verdict"] = prove_runs.REFUTED
    prove_runs.main(prove_runs.parse_args(["--runs", str(run)]))
    entry = lean_of(run)
    assert entry["lean"] == prove_runs.CLAIMED_INVALID and entry["cex"]["verdict"] == prove_runs.REFUTED
    assert world["cex"] == [("tsp_qwen_host_20261125_000000", "opus", prove_runs.NO_COUNTEREXAMPLE)]
    assert prove_runs.proofs_today() == 3  # two proofs and one search count toward the day's cap


def test_unmodelled_runs_are_checked_again_once_modelled(world: Dict[str, Any]) -> None:
    run = make_run(world["runs"], "gisp_qwen_host_20261125_000000", "clique")
    (run / "lean.json").write_text(json.dumps({"problem": "gisp", "lean": prove_runs.NO_LEAN_MODEL}))
    world["outcomes"] = [prove_runs.PROVED_VALID]
    assert prove_runs.main(prove_runs.parse_args(["--new"]))[0]["lean"] == prove_runs.PROVED_VALID


def test_a_proof_failed_before_gets_its_counterexample_search(world: Dict[str, Any]) -> None:
    run = make_run(world["runs"], "jssp_qwen_host_20261123_000000", "cut E")
    world["outcomes"] = [prove_runs.NOT_PROVED, prove_runs.CLAIMED_INVALID]
    prove_runs.main(prove_runs.parse_args(["--runs", str(run), "--cex_model", ""]))  # as before 30 Nov
    assert "cex" not in lean_of(run) and not world["cex"]
    prove_runs.main(prove_runs.parse_args(["--new"]))  # no new proof (cached), only the search
    assert len(world["asked"]) == 2 and len(world["cex"]) == 1 and "cex" in lean_of(run)


def test_the_cap_between_two_provers_keeps_and_counts_the_first(world: Dict[str, Any]) -> None:
    """1 Dec: the cap hit after Sonnet's attempt lost it, so every tick redid Sonnet's proof."""
    run = make_run(world["runs"], "tsp_qwen_host_20261125_000000", "cut F")
    world["outcomes"] = [prove_runs.NOT_PROVED, prove_runs.PROVED_VALID]
    prove_runs.main(prove_runs.parse_args(["--runs", str(run), "--max_per_day", "1"]))
    assert not (run / "lean.json").exists() and prove_runs.proofs_today() == 1
    prove_runs.main(prove_runs.parse_args(["--runs", str(run), "--max_per_day", "1"]))  # nothing left today
    assert [m for _, m, _ in world["asked"]] == ["sonnet"]
    prove_runs.main(prove_runs.parse_args(["--runs", str(run), "--max_per_day", "3"]))
    assert [m for _, m, _ in world["asked"]] == ["sonnet", "opus"]  # Sonnet not redone
    entry = lean_of(run)
    assert entry["lean"] == prove_runs.PROVED_VALID and [a["model"] for a in entry["attempts"]] == ["sonnet", "opus"]
    assert prove_runs.proofs_today() == 2


def test_a_claimed_invalid_cut_goes_to_the_counterexample_agent(world: Dict[str, Any]) -> None:
    run = make_run(world["runs"], "gisp_qwen_host_20261125_000000", "clique G")
    world["outcomes"] = [prove_runs.CLAIMED_INVALID]
    world["cex_verdict"] = prove_runs.REFUTED
    prove_runs.main(prove_runs.parse_args(["--runs", str(run)]))
    assert [m for _, m, _ in world["asked"]] == ["sonnet"] and len(world["cex"]) == 1
    assert lean_of(run)["cex"]["verdict"] == prove_runs.REFUTED


def test_requests_get_a_verdict_and_stay_open_for_the_other_agents(world: Dict[str, Any]) -> None:
    run = make_run(world["runs"], "tsp_sonnet_host_20261207_000000", "cut H", state="running")
    (run / "lean").mkdir()
    for k, code in enumerate(["proved", "unproved", "false", "refuted"], start=1):
        (run / "lean" / f"request_{k:02d}.json").write_text(json.dumps(
            {"code": code, "idea": "i", "fitness": 1.0, "generator": "Push"}))
    world["verdicts"] = {"refuted": prove_runs.REFUTED}
    world["outcomes"] = [prove_runs.PROVED_SAFE, prove_runs.NOT_PROVED, prove_runs.CLAIMED_INVALID]
    world["cex_verdict"] = prove_runs.REFUTED
    prove_runs.main(prove_runs.parse_args(["--requests"]))
    verdicts = [json.loads((run / "lean" / f"verdict_{k:02d}.json").read_text())["verdict"] for k in (1, 2, 3, 4)]
    assert sorted(verdicts) == ["proved", "refuted", "refuted", "unproved"] and not (run / "lean.json").exists()
    assert [m for _, m, _ in world["asked"]] == ["sonnet"] * 3 and len(world["cex"]) == 1
    assert not prove_runs.pending_requests()
    cache = prove_runs.load_cache()
    assert cache[prove_runs.code_key("tsp", "unproved")]["partial"]  # Opus may still try it at the end
