"""
The counterexample filter of a run (main.py --counterexample_filter): a cut that passed the cheap
checks is tried on the problem's tiny instances (proving/falsify.py), on the instances where an
agent once found a counterexample (agent_instances.json) and on those the Lean checks of this run
brought back. Refused only if REFUTED: some instance loses every optimal solution. A safe cut stays.

The cut's code runs in a child process (python -m proving.filter, the request on stdin) with a
timeout; a timeout or a crash refuses nothing: the filter only removes cuts shown to be false.
    python -m proving.filter --export       (from src/, on the Mac: rewrites agent_instances.json)
"""
import argparse
import json
import logging
import os
import subprocess
import sys
from typing import Any, Dict, List, Optional

from proving.counterexample import agent_instances, decode
from proving.falsify import REFUTED, Verdict, falsify, tiny_instances
from proving.problems import LEAN_PROBLEMS

SRC_DIR: str = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
INSTANCES_FILE: str = os.path.join(SRC_DIR, "proving", "agent_instances.json")  # in git: sent to the lab
TIMEOUT: float = 60  # seconds per cut
RESULT: str = "FILTER_RESULT "  # the child's answer is the line that starts with it (Gurobi prints too)
MAX_SHOWN: int = 1500  # characters of the instance and of the point shown to the LLM

logger: logging.Logger = logging.getLogger(__name__)


def usable(problem: str, raw: Dict[str, Any]) -> bool:
    """An instance (JSON form) inside the assumptions of the problem's Lean model."""
    try:
        return problem not in LEAN_PROBLEMS or not LEAN_PROBLEMS[problem].assumptions(decode(raw["args"]))
    except Exception:  # malformed
        return False


def search(problem: str, code: str, extra: List[Dict[str, Any]]) -> Verdict:
    """The safety test alone, the agents' instances first (the validity test would not refuse a cut)."""
    instances = [{"name": raw["name"], "args": decode(raw["args"])} for raw in extra]
    return falsify(problem, code, instances + tiny_instances(problem), check_validity=False)


class CounterexampleFilter:
    """`refutation(code)`: why the cut is false, with its counterexample, or None."""

    def __init__(self, problem: str, timeout: float = TIMEOUT, instances_file: str = INSTANCES_FILE) -> None:
        self.problem: str = problem
        self.timeout: float = timeout
        self.extra: List[Dict[str, Any]] = []
        if os.path.exists(instances_file):
            with open(instances_file) as f:
                for raw in json.load(f).get(problem, []):
                    self.add(raw)

    def add(self, raw: Dict[str, Any]) -> bool:
        """One more instance ({"name", "args"} in JSON form); False if known or not usable."""
        if not usable(self.problem, raw) or raw["args"] in [e["args"] for e in self.extra]:
            return False
        self.extra.append({"name": raw["name"], "args": raw["args"]})
        return True

    def refutation(self, code: str) -> Optional[str]:
        request: str = json.dumps({"problem": self.problem, "code": code, "extra": self.extra})
        try:
            child = subprocess.run([sys.executable, "-m", "proving.filter"], cwd=SRC_DIR, input=request,
                                   capture_output=True, text=True, timeout=self.timeout)
        except subprocess.TimeoutExpired:
            logger.warning(f"counterexample filter: no answer in {self.timeout:g} s, the cut goes on")
            return None
        line: Optional[str] = next((l for l in child.stdout.splitlines() if l.startswith(RESULT)), None)
        if line is None:
            logger.warning(f"counterexample filter failed, the cut goes on: {child.stderr[-300:]}")
            return None
        verdict: Dict[str, Any] = json.loads(line[len(RESULT):])
        return describe(verdict["counterexample"]) if verdict["verdict"] == REFUTED else None


def describe(found: Dict[str, Any]) -> str:
    optimum: Optional[float] = found["cut_optimum"]
    after: str = "it has no feasible solution left" if optimum is None else f"its best solution costs {optimum:g}"
    return (f"on the small instance {found['instance']}, the optimal cost is {found['base_optimum']:g}, and with "
            f"your cut {after}.\nInstance: {json.dumps(found['args'])[:MAX_SHOWN]}\nAn optimal solution your cut "
            f"removes (nonzero values): {json.dumps(found['point'])[:MAX_SHOWN]}\nIt violates: {found['row'][:400]}")


def export(path: str = INSTANCES_FILE) -> Dict[str, int]:
    """agent_instances.json from the runs' lean.json; returns how many instances per problem."""
    kept = {p: [i for i in found if usable(p, i)] for p, found in agent_instances().items()}
    with open(path, "w") as f:
        json.dump(kept, f, indent=1)
        f.write("\n")
    return {p: len(found) for p, found in kept.items()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Counterexample filter (the child process of a run)")
    parser.add_argument("--export", action="store_true", help="rewrite agent_instances.json from runs/*/lean.json")
    if parser.parse_args().export:
        print(export())
    else:
        asked: Dict[str, Any] = json.load(sys.stdin)
        answer: Dict[str, Any] = search(asked["problem"], asked["code"], asked["extra"]).to_dict()
        print("\n" + RESULT + json.dumps({k: answer[k] for k in ("verdict", "error", "counterexample")}), flush=True)
