"""evolution/lean_exchange.py: requests, verdicts and the choice of the winner, without Lean."""
import json
from pathlib import Path
from typing import List, Optional

import pytest

from evolution.individual import SEED, Individual
from evolution.lean_exchange import PROVED, REFUTED, UNPROVED, LeanExchange
from evolution.population import Population


class FakeFilter:
    def __init__(self, false_codes: List[str]) -> None:
        self.false_codes, self.added = false_codes, []

    def add(self, raw: dict) -> bool:
        self.added.append(raw)
        return True

    def refutation(self, code: str) -> Optional[str]:
        return "false" if code in self.false_codes else None


def population() -> Population:
    pop = Population(3)
    pop.set_generation([Individual("i", "seed", 10.0, SEED), Individual("i", "a", 12.0), Individual("i", "b", 14.0)])
    pop.set_generation([Individual("i", "b2", 15.0), Individual("i", "c", 20.0), Individual("i", "d", 18.0)])
    return pop


def reply(exchange: LeanExchange, number: int, verdict: str, **more: object) -> None:
    folder = Path(exchange.folder)
    code = json.loads((folder / f"request_{number:02d}.json").read_text())["code"]
    (folder / f"verdict_{number:02d}.json").write_text(json.dumps({"code": code, "verdict": verdict, **more}))


def test_request_every_n_generations_and_once_per_cut(tmp_path: Path) -> None:
    pop, exchange = population(), LeanExchange(str(tmp_path), every=2)
    exchange.generation_done(pop)  # generation 1: nothing
    assert not list(Path(exchange.folder).iterdir())
    exchange.every = 1
    exchange.generation_done(pop)
    exchange.generation_done(pop)
    assert [e["fitness"] for e in exchange._read("request").values()] == [20.0, 18.0]


def test_a_refuted_cut_leaves_with_those_its_counterexample_breaks(tmp_path: Path) -> None:
    pop = population()
    cex = FakeFilter(["d"])
    exchange = LeanExchange(str(tmp_path), every=1, cex_filter=cex)
    exchange.generation_done(pop)
    reply(exchange, 1, REFUTED, instance={"name": "k", "args": {}})
    assert exchange.collect(pop) and not exchange.collect(pop)
    assert cex.added and [i.code for i in pop.current] == ["b2", "b", "a"] and pop.best.code == "b2"
    assert [i.code for i in pop.history[0]] == ["seed", "a", "b"]  # the record is kept
    # a resumed run reads the same verdicts again
    again = LeanExchange(str(tmp_path), every=1, cex_filter=FakeFilter(["d"]))
    again.collect(pop)
    assert pop.best.code == "b2"


def test_the_winner_is_the_best_proved_cut(tmp_path: Path) -> None:
    pop, exchange = population(), LeanExchange(str(tmp_path), every=5)
    verdicts = iter([UNPROVED, REFUTED, PROVED])
    asked: List[int] = []

    def mac(_seconds: float) -> None:
        asked.append(1)
        reply(exchange, len(asked), next(verdicts))

    assert exchange.choose_winner(pop, wait_minutes=10, sleep=mac) == PROVED
    assert pop.best.code == "b2" and len(asked) == 3
    winner = json.loads((tmp_path / "lean" / "winner.json").read_text())
    assert winner["settled"] and [b["code"] for b in winner["better_without_proof"]] == ["c"]


def test_no_verdict_in_time_keeps_the_best_cut_marked_unproved(tmp_path: Path) -> None:
    pop, exchange = population(), LeanExchange(str(tmp_path), every=5)
    assert exchange.choose_winner(pop, wait_minutes=0) == UNPROVED
    assert pop.best.code == "c" and not json.loads((tmp_path / "lean" / "winner.json").read_text())["settled"]
