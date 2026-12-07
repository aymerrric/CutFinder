"""proving/counterexample.py: the instances an agent proposes are decoded and CHECKED (Gurobi)."""
import json
from pathlib import Path

from proving import counterexample
from proving.falsify import NO_COUNTEREXAMPLE, REFUTED, SAFE_NOT_VALID


def test_decode_gives_back_create_model_arguments() -> None:
    raw = {"N": [1, 2], "A": [[1, 2]], "c": {"(1, 2)": 3}, "d": {"1": 2}, "times": [[1, 2]]}
    assert counterexample.decode(raw) == {"N": [1, 2], "A": [(1, 2)], "c": {(1, 2): 3}, "d": {1: 2},
                                          "times": [(1, 2)]}


def test_every_problem_has_an_example_the_checker_reads() -> None:
    for problem in ("tsp", "cwlp", "jssp", "mcnd", "gisp", "corridor", "imo6"):
        instances = json.loads(counterexample.example_instance(problem))
        rows = counterexample.check(problem, "pass", instances)  # an empty cut: never a counterexample
        assert [r["verdict"] for r in rows] == [NO_COUNTEREXAMPLE], (problem, rows)


def test_try_folder_and_the_strongest_verdict(tmp_path: Path, capsys) -> None:
    (tmp_path / "meta.json").write_text(json.dumps({"problem": "tsp"}))
    (tmp_path / "cut.py").write_text('m.addConstr(m._x[1, 2] == 1, name="force")')
    (tmp_path / "instances.json").write_text(counterexample.example_instance("tsp"))
    rows = counterexample.try_folder(str(tmp_path))
    assert rows[0]["verdict"] in (SAFE_NOT_VALID, REFUTED) and "row violated" in capsys.readouterr().out
    assert (tmp_path / "tried.jsonl").read_text().count("\n") == 1  # every try is kept
    assert counterexample.best([{"verdict": SAFE_NOT_VALID}, {"verdict": REFUTED, "broken_assumptions": ["hn"]},
                                {"verdict": "ERROR"}])["verdict"] == REFUTED
    assert counterexample.best([])["verdict"] == NO_COUNTEREXAMPLE


def test_a_degenerate_instance_does_not_count_against_other_cuts(tmp_path: Path) -> None:
    """7 Dec: a 1x1 grid had refuted 342 stored IMO6 cuts, a single cell 67 Corridor cuts."""
    for run, problem, args in (("a", "imo6", {"N": 1}), ("b", "imo6", {"N": 3}), ("c", "corridor", {"nodes": [0, 1], "reserves": [0]}),
                               ("d", "cwlp", {"I": [1]})):
        (tmp_path / run).mkdir()
        (tmp_path / run / "lean.json").write_text(json.dumps(
            {"run": run, "problem": problem, "cex": {"verdict": "REFUTED", "name": "x", "args": args}}))
    found = counterexample.agent_instances(str(tmp_path))
    assert {p: [i["args"] for i in v] for p, v in found.items()} == {"imo6": [{"N": 3}], "cwlp": [{"I": [1]}]}
