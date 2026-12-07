"""proving/filter.py: a false cut is refused with its counterexample, a true or slow one goes on."""
import json
from pathlib import Path

import pytest

from proving.filter import INSTANCES_FILE, CounterexampleFilter

FALSE_CUT: str = "m.addConstr(m._x[1, 2] + m._x[2, 1] == 0)"  # no tour may use the pair 1-2
TRUE_CUT: str = "m.addConstrs(m._x[i, j] + m._x[j, i] <= 1 for i in range(2, n + 1) for j in range(2, n + 1) if i < j)"


def test_false_cut_refused_true_cut_kept() -> None:
    cex = CounterexampleFilter("tsp")
    why = cex.refutation(FALSE_CUT)
    assert why is not None and "optimal cost" in why and "Instance:" in why
    assert cex.refutation(TRUE_CUT) is None
    assert cex.refutation("m.addConstr(undefined_name <= 1)") is None  # an error is not a counterexample


def test_a_timeout_refuses_nothing() -> None:
    assert CounterexampleFilter("tsp", timeout=0.01).refutation(FALSE_CUT) is None


def test_added_instances_are_used_once_and_must_fit_the_lean_model(tmp_path: Path) -> None:
    file = tmp_path / "instances.json"
    file.write_text(json.dumps({}))
    cex = CounterexampleFilter("tsp", instances_file=str(file))
    costs = {str((i, j)): 1.0 for i in range(1, 8) for j in range(1, 8) if i != j}
    raw = {"name": "seven", "args": {"n": 7, "c": costs}}
    only_seven: str = "if n == 7:\n    m.addConstr(m._x.sum() <= 6)"  # the tiny instances have 4 to 6 cities
    assert cex.refutation(only_seven) is None
    assert cex.add(raw) and not cex.add(raw)
    assert "seven" in (cex.refutation(only_seven) or "")
    assert not cex.add({"name": "broken", "args": {"n": "x"}})


def test_the_exported_instances_load() -> None:
    with open(INSTANCES_FILE) as f:
        for problem, found in json.load(f).items():
            assert len(CounterexampleFilter(problem).extra) == len(found)
