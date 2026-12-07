"""
Lean proofs DURING a run (main.py --lean_every n). Lean is only on the Mac, the run is on the lab, so
they talk through files of the run's folder, copied both ways by the Mac's fetch job:
    runs/<run>/lean/request_<k>.json   written here: the best cut without a verdict, every n generations
    runs/<run>/lean/verdict_<k>.json   written by prove_runs.py on the Mac, then sent to the lab
Verdicts: PROVED (valid or safe), REFUTED (a checked counterexample, whose instance joins the run's
filter) or UNPROVED (no proof found: the cut stays a parent but cannot win).
At the end of the run `choose_winner` waits for the missing verdicts, then takes the best PROVED cut;
lean/winner.json says what was chosen and which better cuts had no proof.
"""
import json
import logging
import os
import time
from typing import Any, Callable, Dict, List, Optional

from evolution.individual import COPY, SEED, Individual
from evolution.population import Population

PROVED, REFUTED, UNPROVED = "proved", "refuted", "unproved"
FOLDER: str = "lean"
POLL_SECONDS: float = 60

logger: logging.Logger = logging.getLogger(__name__)


def write_json(path: str, data: Dict[str, Any]) -> None:
    """Whole or not at all: the other side may copy the file at any moment."""
    with open(path + ".tmp", "w") as f:
        json.dump(data, f, indent=1)
    os.replace(path + ".tmp", path)


class LeanExchange:
    """The lab side. `cex_filter`: the run's CounterexampleFilter, or None."""

    def __init__(self, run_dir: str, every: int, cex_filter: Optional[Any] = None) -> None:
        self.folder: str = os.path.join(run_dir, FOLDER)
        os.makedirs(self.folder, exist_ok=True)
        self.every: int = every
        self.filter: Optional[Any] = cex_filter
        self.refuted: Dict[str, str] = {}  # code -> why (a verdict, or the filter after a new instance)
        self.seen: int = 0  # refuted verdicts already applied

    def _read(self, kind: str) -> Dict[str, Dict[str, Any]]:
        """code -> content of its request_*.json or verdict_*.json."""
        found: Dict[str, Dict[str, Any]] = {}
        for name in sorted(os.listdir(self.folder)):
            if name.startswith(kind + "_") and name.endswith(".json"):
                with open(os.path.join(self.folder, name)) as f:
                    entry: Dict[str, Any] = json.load(f)
                found[entry["code"]] = entry
        return found

    def verdicts(self) -> Dict[str, str]:
        return {code: entry["verdict"] for code, entry in self._read("verdict").items()}

    def ranking(self, population: Population) -> List[Individual]:
        """Every cut of the run that is not refuted, best first, each code once."""
        found: Dict[str, Individual] = {}
        for ind in population.all_individuals():
            if ind.code not in self.refuted and (ind.code not in found or ind.fitness > found[ind.code].fitness):
                found[ind.code] = ind
        return sorted(found.values(), key=lambda ind: ind.fitness, reverse=True)

    def request(self, ind: Individual, generation: int) -> None:
        number: int = len(self._read("request")) + 1
        write_json(os.path.join(self.folder, f"request_{number:02d}.json"), {
            "code": ind.code, "idea": ind.idea, "fitness": ind.fitness, "generator": ind.generator,
            "claim": ind.claim, "id": ind.id, "generation": generation, "time": time.time()})
        logger.info(f"Lean: proof asked for the cut of fitness {ind.fitness:.3f} ({ind.generator})")

    def collect(self, population: Population) -> bool:
        """Apply the new verdicts: a refuted cut leaves the population, its counterexample joins the
        filter, and the current generation goes through the filter again. True if something changed."""
        bad: List[Dict[str, Any]] = [v for v in self._read("verdict").values() if v["verdict"] == REFUTED]
        if len(bad) == self.seen:
            return False
        self.seen = len(bad)
        new_instance: bool = False
        for entry in bad:
            self.refuted.setdefault(entry["code"], "refuted by the Lean check")
            if self.filter is not None and entry.get("instance"):
                new_instance = self.filter.add(entry["instance"]) or new_instance
        if new_instance:
            for code in {ind.code for ind in population.current} - set(self.refuted):
                why: Optional[str] = self.filter.refutation(code)
                if why:
                    self.refuted[code] = why
        return self.drop(population)

    def drop(self, population: Population) -> bool:
        """Replace the refuted cuts of the current generation by the best other cuts of the run, and
        set `best` again. The history is the record of the run: unchanged."""
        if not any(ind.code in self.refuted for ind in population.current + [population.best]):
            return False
        ranking: List[Individual] = self.ranking(population)
        if not ranking:  # even the seed cut: nothing to go on with
            raise RuntimeError("every cut of the run is refuted")
        used = {ind.code for ind in population.current}
        spare: List[Individual] = [ind for ind in ranking if ind.code not in used]
        for k, ind in enumerate(population.current):
            if ind.code in self.refuted:
                logger.info(f"Lean: cut of fitness {ind.fitness:.3f} is refuted and leaves the population")
                population.current[k] = (spare.pop(0) if spare else ranking[0]).copy(COPY)
        population.best = ranking[0]
        return True

    def generation_done(self, population: Population) -> None:
        """Apply the verdicts that arrived; every `every` generations, ask for the next proof."""
        self.collect(population)
        if population.generation and population.generation % self.every == 0:
            asked = self._read("request")
            best: Optional[Individual] = next(
                (i for i in self.ranking(population) if i.code not in asked and i.generator != SEED), None)
            if best is not None:
                self.request(best, population.generation)

    def choose_winner(self, population: Population, wait_minutes: float,
                      sleep: Callable[[float], None] = time.sleep) -> str:
        """`population.best` = the best proved cut. Waits up to `wait_minutes` for a verdict on every
        cut ranked above it (one request at a time, best first). No proved cut at all: the best cut
        not refuted stays, and the status says so (prove_runs.py checks it later, as for any run)."""
        deadline: float = time.time() + 60 * wait_minutes
        while True:
            self.collect(population)
            verdicts: Dict[str, str] = self.verdicts()
            ranking: List[Individual] = self.ranking(population)
            # the best cut that is proved or still without verdict (the seed cut is a known valid cut)
            first: Optional[Individual] = next((i for i in ranking if verdicts.get(i.code) != UNPROVED), None)
            settled: bool = first is None or first.generator == SEED or verdicts.get(first.code) == PROVED
            if settled or time.time() >= deadline:
                break
            if first.code not in self._read("request"):
                self.request(first, population.generation)
            sleep(POLL_SECONDS)
        winner: Optional[Individual] = next((i for i in ranking if verdicts.get(i.code) == PROVED), None)
        status: str = PROVED if winner is not None else UNPROVED
        population.best = winner or ranking[0]
        write_json(os.path.join(self.folder, "winner.json"), {
            "status": status, "settled": settled, "fitness": population.best.fitness, "code": population.best.code,
            "better_without_proof": [{"fitness": i.fitness, "verdict": verdicts.get(i.code), "code": i.code}
                                     for i in ranking if i.fitness > population.best.fitness],
            "refuted": [{"code": code, "why": why} for code, why in self.refuted.items()]})
        logger.info(f"Lean: the winner has fitness {population.best.fitness:.3f} ({status}, "
                    f"{'every better cut has a verdict' if settled else 'some verdicts are missing'})")
        return status
