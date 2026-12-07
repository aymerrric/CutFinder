"""
Library entry tsp_sonnet_hibou_20261123_171420_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_sonnet_hibou_20261123_171420_sonnet_agent.lean (same folder). Source: tsp_sonnet_hibou_20261123_171420_sonnet_agent.

IDEA: Parent 2 (fitness 27.18) is the stronger parent, so keep its structure: nearest-neighbour cluster SECs of sizes 3..9, 2-cycle rows for the 3 nearest neighbours, and the depot-linked u bounds. From Parent 1, add a few triple rows built from the nearest neighbours, which are the 3-city SECs with sum <= 2. Because Parent 2 already contains the size-3 cluster (i plus its 2 nearest), only the (i, order[0], order[2]) and (i, order[1], order[2]) triples are new, and the `_seen` set skips any duplicates. The SEC rows are valid because the arcs inside a proper subset S of a Hamiltonian cycle form disjoint paths, so there are at most |S|-1 of them (this needs |S| < n). The 2-cycle rows are valid for n >= 3. The depot bounds hold because the city right after the depot has u=2 and the city right before the return has u=n. The few extra triple rows add little LP weight while tightening the local structure.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
n_ = m._n
_seen = set()
_pairs = set()
for i in range(1, n_ + 1):
    order = sorted((t for t in range(1, n_ + 1) if t != i), key=lambda t: c[i, t] + c[t, i])
    for j in order[:3]:
        p = (min(i, j), max(i, j))
        if p not in _pairs:
            _pairs.add(p)
            m.addConstr(x[p[0], p[1]] + x[p[1], p[0]] <= 1, name=f"x2c_{p[0]}_{p[1]}")
    for k in (2, 3, 4, 5, 6, 7, 8):
        if k + 1 >= n_:
            continue
        S = tuple(sorted([i] + order[:k]))
        if S in _seen:
            continue
        _seen.add(S)
        m.addConstr(
            gp.quicksum(x[a, b] for a in S for b in S if a != b) <= len(S) - 1,
            name=f"xsec_{i}_{k}",
        )
    if n_ > 4:
        for (p, q) in ((0, 2), (1, 2)):
            S = tuple(sorted([i, order[p], order[q]]))
            if S in _seen:
                continue
            _seen.add(S)
            m.addConstr(
                gp.quicksum(x[a, b] for a in S for b in S if a != b) <= 2,
                name=f"xtri_{i}_{p}_{q}",
            )
for i in range(2, n_ + 1):
    m.addConstr(u[i] >= 2 + (n_ - 2) * x[i, 1], name=f"xlbdep_{i}")
    m.addConstr(u[i] <= n_ - (n_ - 2) * x[1, i], name=f"xubdep_{i}")
