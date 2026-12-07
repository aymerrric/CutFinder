"""
The problems that have a Lean formulation (lean/EvoCut/Problems/<Name>.lean, written by hand from
the problem's create_model), and the assumptions each one makes on the data.

A proof holds for every instance that satisfies the assumptions of the Lean `Params` structure.
`assumptions` is the same list in Python: it says which ones an instance breaks, so that the
instance sets can be checked (prove_cut.py does it on the sets it finds on disk).
"""
import os
from dataclasses import dataclass
from typing import Any, Callable, Dict, List

from utils import parameters

Args = Dict[str, Any]  # the arguments of a problem's create_model


@dataclass
class LeanProblem:
    name: str  # a key of problems.PROBLEMS
    module: str  # the Lean module of its formulation, e.g. "EvoCut.Problems.Tsp"
    namespace: str  # the namespace of its Params, Vars, Feasible, formulation
    assumptions: Callable[[Args], List[str]]  # instance -> the data assumptions it breaks

    def source(self, lean_dir: str = parameters.LEAN_DIR) -> str:
        """The text of the Lean formulation (shown to the LLM)."""
        with open(os.path.join(lean_dir, *self.module.split(".")) + ".lean") as f:
            return f.read()


def tsp_assumptions(args: Args) -> List[str]:
    broken: List[str] = []
    if args["n"] < 4:
        broken.append(f"hn: {args['n']} cities, at least 4 are assumed")
    if any(cost < 0 for cost in args["c"].values()):
        broken.append("hc_nn: a travel cost is negative")
    return broken


def cwlp_assumptions(args: Args) -> List[str]:
    broken: List[str] = []
    if not args["I"]:
        broken.append("hnI: no customer")
    if any(d <= 0 for d in args["d"].values()):
        broken.append("hd_pos: a demand is not positive")
    if any(u < 0 for u in args["u"].values()):
        broken.append("hu_nn: a capacity is negative")
    if any(f < 0 for f in args["f"].values()):
        broken.append("hf_nn: an opening cost is negative")
    if any(c < 0 for c in args["c"].values()):
        broken.append("hc_nn: an assignment cost is negative")
    return broken


def jssp_assumptions(args: Args) -> List[str]:
    broken: List[str] = []
    n_machines: int = args["n_machines"]
    if n_machines < 1:
        broken.append("hnM: no machine")
    if any(t <= 0 for row in args["times"] for t in row):
        broken.append("htimes_pos: a processing time is not positive")
    if any(sorted(row) != list(range(n_machines)) for row in args["machines"]):
        broken.append("hmachines_inj: a job does not visit every machine exactly once")
    return broken


def mcnd_assumptions(args: Args) -> List[str]:
    broken: List[str] = []
    nodes = set(args["N"])
    if any(v < 0 for v in args["c"].values()):
        broken.append("hc_nn: a flow cost is negative")
    if any(v < 0 for v in args["f"].values()):
        broken.append("hf_nn: an opening cost is negative")
    if any(v < 0 for v in args["u"].values()):
        broken.append("hu_nn: a capacity is negative")
    if any(v <= 0 for v in args["d"].values()):
        broken.append("hd_pos: a demand is not positive")
    if any(args["O"][k] == args["D"][k] for k in args["K"]):
        broken.append("hOD: a commodity's origin is its destination")
    if any(i == j for (i, j) in args["A"]):
        broken.append("hloop: an arc is a loop")
    if len(set(map(tuple, args["A"]))) != len(args["A"]):
        broken.append("harc_inj: two arcs join the same ordered pair")
    if any(i not in nodes or j not in nodes for (i, j) in args["A"]) or any(
            args["O"][k] not in nodes or args["D"][k] not in nodes for k in args["K"]):
        broken.append("an arc, origin or destination is not a node of N")
    return broken


def gisp_assumptions(args: Args) -> List[str]:
    broken: List[str] = []
    n: int = len(args["nodes"])
    if list(args["nodes"]) != list(range(n)):
        broken.append("the nodes are not 0..n-1 (the Lean index of a node is its number)")
    for name, edges in (("hP_lt", args["permanent"]), ("hR_lt", args["removable"])):
        if any(not (0 <= i < j < n) for (i, j) in edges):
            broken.append(f"{name}: an edge is not a pair i < j of nodes")
    if len(set(map(tuple, args["removable"]))) != len(args["removable"]):
        broken.append("hR_inj: two removable edges join the same pair")
    if args["weight"] < 0:
        broken.append("hweight_nn: the weight is negative")
    if args["cost"] < 0:
        broken.append("hcost_nn: the cost is negative")
    return broken


def corridor_assumptions(args: Args) -> List[str]:
    broken: List[str] = []
    n: int = len(args["nodes"])
    if list(args["nodes"]) != list(range(n)):
        broken.append("the cells are not 0..n-1 (the Lean index of a cell is its number)")
    if n < 2:
        broken.append("hn2: fewer than two cells")
    if not args["reserves"] or any(not (0 <= r < n) for r in args["reserves"]):
        broken.append("hnR: no reserve, or a reserve is not a cell")
    if len(set(args["reserves"])) < 2:
        broken.append("hR2: fewer than two different reserves (nothing to connect)")
    if any(i == j for (i, j) in args["edges"]):
        broken.append("hloop: an edge is a loop")
    if len({frozenset(e) for e in args["edges"]}) != len(args["edges"]):
        broken.append("hedge_inj: two edges join the same two cells")
    if any(v < 0 for v in args["cost"].values()):
        broken.append("hcost_nn: a cost is negative")
    if any(v < 0 for v in args["utility"].values()):
        broken.append("hutility_nn: a utility is negative")
    return broken


def imo6_assumptions(args: Args) -> List[str]:
    return [] if args["N"] >= 2 else ["hN2: the grid is smaller than 2 x 2"]


LEAN_PROBLEMS: Dict[str, LeanProblem] = {
    "tsp": LeanProblem("tsp", "EvoCut.Problems.Tsp", "EvoCut.Tsp", tsp_assumptions),
    "cwlp": LeanProblem("cwlp", "EvoCut.Problems.Cwlp", "EvoCut.Cwlp", cwlp_assumptions),
    "jssp": LeanProblem("jssp", "EvoCut.Problems.Jssp", "EvoCut.Jssp", jssp_assumptions),
    # 30 Nov 2026 (user's request): the four other problems; not reviewed by a human yet
    "mcnd": LeanProblem("mcnd", "EvoCut.Problems.Mcnd", "EvoCut.Mcnd", mcnd_assumptions),
    "gisp": LeanProblem("gisp", "EvoCut.Problems.Gisp", "EvoCut.Gisp", gisp_assumptions),
    "corridor": LeanProblem("corridor", "EvoCut.Problems.Corridor", "EvoCut.Corridor", corridor_assumptions),
    "imo6": LeanProblem("imo6", "EvoCut.Problems.Imo6", "EvoCut.Imo6", imo6_assumptions),
}


def broken_assumptions(problem: LeanProblem, instances: List[Dict[str, Any]]) -> Dict[str, List[str]]:
    """Instance name -> the assumptions it breaks (only the instances that break one)."""
    report: Dict[str, List[str]] = {}
    for instance in instances:
        broken: List[str] = problem.assumptions(instance["args"])
        if broken:
            report[instance["name"]] = broken
    return report
