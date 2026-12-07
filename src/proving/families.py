"""
The fixed list of cut families the proof library is searched by (user, 7 Dec 2026). The labels an
LLM wrote freely were 407 names for 115 proofs ("2-cycle elimination" under a dozen wordings).
FAMILIES gives, per problem, each family's name and the pattern that recognises a free label:
the first pattern found wins, so the order matters (special before general).
"""
import re
from typing import Dict, List, Tuple

OTHER: str = "other"
FAMILIES: Dict[str, List[Tuple[str, str]]] = {
    "tsp": [
        ("reduced-cost fixing", r"reduced.cost"),
        ("objective lower bound", r"1-tree|held-karp|lagrangian|objective|cost bound|cost lower|arc cost\)"),
        ("flow formulation", r"commodity flow|\bflow (formulation|linking)|arc flow|depot outflow|flow into depot"
                             r"|flow conservation|single-commodity"),
        ("sum of positions", r"sum of (mtz )?positions|position sum"),
        ("subtour on 3 nodes", r"3-cycle|triangle|triple|3-node|size-3 |\|s\|=3|sets of size 3"),
        ("depot position bounds", r"((?<!non-)depot|position).*(bound|arcs)|bounds.*((?<!non-)depot|position)|position (lower|upper)"
                                  r"|of u to depot|lifted mtz bounds"),
        ("2-cycle elimination", r"2-cycle|anti-?parallel|size.2\b|size two|cardinality two|of length 2|2-node|node pairs"
                                r"|2-element|2-subset|for pairs|x_ij \+ x_ji|x\[i,j\] \+ x\[j,i\]|arc.pair|pairwise"
                                r"|s = \{a, b\}|pair (cut|subtour)|implied|arc exclusion|reversal|immediate return"
                                r"|cycle (exclusion|elimination)"),
        ("lifted MTZ", r"mtz|desrochers|lifted consecutive"),
        ("subtour on node sets", r"subtour|dfj|gsec|cut-set|cluster|clique|comb"),
        ("degree rows", r"degree|assignment|arc packing|flow balance|in/out|linking x_ij"),
    ],
    "cwlp": [
        ("fixing x = 0", r"fixing"),
        ("conflict clique", r"clique|conflict|one-third|2 y_j"),
        ("customers per warehouse", r"customer.count|customer count|count bound|per-warehouse|kmax|fitting customers"),
        ("slot cover", r"slot"),
        ("minimum number of warehouses", r"minimum number|cardinality|k_min|facility cover|capacity cover by|lifted capacity"
                                         r"|prefix cover"),
        ("total capacity covers demand", r"aggregate|total capacity|utilization|dynamic capacity"),
        ("strong linking", r"linking|variable upper bound|open.facility|x_ij <= y_j"),
        ("model rows repeated", r"repeated|trivial"),
    ],
    "jssp": [
        ("head + load + tail bound", r"head.*tail|critical path|one-machine|head \+|jackson"),
        ("sum of heads or tails", r"head-sum|tail-sum"),
        ("average load bound", r"average"),
        ("job tail bound", r"job.tail|tail lower|tail bound|successor|job tail|remaining processing"),
        ("job length bound", r"job.length|longest job|job load|job.completion|job completion|last operation"),
        ("operation completion bound", r"operation completion|per-operation|single operation"),
        ("machine load bound", r"load|workload|capacity|span|utilization|machine-sequenc|non-overlap|no-overlap"),
        ("disjunctive pairs", r"disjunctive|precedence|pairwise"),
    ],
    "mcnd": [
        ("bundle linking", r"bundle|aggregated arc|total-flow|total flow|x <= d y\)$|big-m linking"),
        ("strong linking x <= d y", r"linking|flow-demand|variable upper bound"),
        ("minimum number of open arcs", r"minimum number|cardinality|lower bound on sum|rounded|sum y >= 1"),
        ("cut-set capacity cover", r"cut-set|cover|node cut|outgoing (capacity|arcs)"),
    ],
    "gisp": [
        ("odd cycle or wheel", r"odd|wheel|5-cycle|hole"),
        ("star or matching around a hub", r"hub|star|matching|partition of common"),
        ("clique with removable edges", r"removable|edge-removal|node-edge|edge-node|x - sum y|mixed|penalty|union graph|tangent"
                                        r"|independence-number"),
        ("clique of permanent edges", r"clique|stable set"),
        ("edge conflict", r"edge|conflict"),
    ],
    "imo6": [
        ("strip packing by holes", r"packing|capacity|hole"),
        ("row start and end rows", r"start/end|row-wise|row start"),
        ("number of strip starts", r"start"),
    ],
    "corridor": [
        ("flow linking", r"flow"),
        ("neighbour and ring covering", r"neighbour|ring"),
        ("hop-distance count bound", r"hop"),
        ("budget bound or fixing", r"budget|cheapest"),
    ],
}


def names(problem: str) -> List[str]:
    return [name for name, _ in FAMILIES.get(problem, [])]


def canonical(problem: str, labels: List[str]) -> List[str]:
    """The families of the list that `labels` (exact names, or free text) stand for, without repeats;
    [OTHER] when none is recognised, [] without labels."""
    known: List[str] = names(problem)
    found: List[str] = []
    for label in labels:
        text: str = label.strip().lower()
        match: str = next((n for n in known if n.lower() == text), "") or next(
            (n for n, pattern in FAMILIES.get(problem, []) if re.search(pattern, text)), "")
        if match and match not in found:
            found.append(match)
    return found or ([OTHER] if labels else [])
