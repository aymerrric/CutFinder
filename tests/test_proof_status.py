"""proof_status.py: the five statuses and the workbook."""
import json
from pathlib import Path

from openpyxl import load_workbook

import proof_status as ps
from evolution.individual import Individual
from evolution.population import Population


def test_status_precedence() -> None:
    assert ps.status("proved_valid", "NO_COUNTEREXAMPLE", None) == (ps.VALID, "")
    assert ps.status("proved_safe", "SAFE_NOT_VALID", None) == (ps.SAFE, "validity")  # safe, not valid
    assert ps.status("skipped_refuted", "REFUTED", None) == (ps.COUNTER, "validity and safety")
    assert ps.status("not_proved", "NO_COUNTEREXAMPLE", "SAFE_NOT_VALID") == (ps.COUNTER, "validity")
    assert ps.status("claimed_invalid", "NO_COUNTEREXAMPLE", "NO_COUNTEREXAMPLE") == (ps.STUDIED, "")
    assert ps.status(None, "NO_COUNTEREXAMPLE", None) == (ps.NOT_STUDIED, "")
    assert ps.status(None, None, None) == (ps.NOT_STUDIED, "")


def make_run(runs: Path, name: str, lean: dict = None) -> None:
    run = runs / name
    run.mkdir(parents=True)
    population = Population(size=1)
    population.set_generation([Individual(code="m.addConstr(x >= 0)", idea="i", fitness=12.0, generator="init")])
    population.save(str(run / "population.json"))
    (run / "status.json").write_text(json.dumps({"state": "finished", "arguments": {
        "problem_name": name.split("_")[0], "model_name": "sonnet", "search": "recall"}}))
    if lean:
        (run / "lean.json").write_text(json.dumps(lean))


def test_the_workbook(tmp_path: Path) -> None:
    runs = tmp_path / "runs"
    make_run(runs, "cwlp_sonnet-recall_host_20261123_000000", {"lean": "proved_valid", "falsify": "NO_COUNTEREXAMPLE"})
    make_run(runs, "mcnd_sonnet-recall_host_20261123_000000", {"lean": "not_proved", "falsify": "SAFE_NOT_VALID"})
    make_run(runs, "tsp_sonnet-recall_host_20261123_000000")
    make_run(runs, "tsp_sonnet-recall_host_20261101_000000")  # before the campaign: left out
    out = ps.build(str(tmp_path / "status.xlsx"), str(runs))
    wb = load_workbook(out)
    assert wb.sheetnames == ["Summary", "Winners", "All stored cuts"]
    rows = list(wb["Winners"].iter_rows(min_row=2, values_only=True))
    assert sorted((r[0], r[2], r[4]) for r in rows) == [
        ("cwlp", "recall", ps.VALID), ("mcnd", "recall", ps.COUNTER), ("tsp", "recall", ps.NOT_STUDIED)]
    summary = [r for r in wb["Summary"].iter_rows(values_only=True) if r and r[0] == "All"]
    assert summary[0][1:7] == (1, 0, 1, 0, 1, 3)  # Valid, Safe, Counter example, Studied, Not studied, Total
