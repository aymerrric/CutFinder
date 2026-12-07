"""
Library entry tsp_muse-spark-1.3-contributor-recall_harpie_20261121_144001_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_muse-spark-1.3-contributor-recall_harpie_20261121_144001_sonnet_agent.lean (same folder). Source: tsp_muse-spark-1.3-contributor-recall_harpie_20261121_144001_sonnet_agent.

IDEA: The Dantzig-Fulkerson-Johnson subtour elimination constraints sum_{i,j in S} x[i,j] <= |S|-1 for every proper S are valid because a feasible tour leaves every proper subset at least once, so with outdegree 1 the internal arcs are |S| minus the leaving arcs <= |S|-1. The MTZ LP allows fractional 2-cycles and 3-cycles on cheap nearby arcs, so adding these cuts for |S|=2,3 removes the assignment-like subtours that make the MTZ bound weak. Restricting to neighborhoods formed by nearest cities keeps only O(n) very sparse rows targeting the likely violated cheap subtours, giving bound lift with negligible LP overhead.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
n = m._n
if n > 2:
    Kp = 10 if n > 10 else n - 1
    Kt = 3 if n > 3 else n - 1
    pairs = set()
    tris = set()
    for i in range(1, n + 1):
        nb = sorted((j for j in range(1, n + 1) if j != i), key=lambda j, i=i: c[i, j])
        for j in nb[:Kp]:
            a, b = (i, j) if i < j else (j, i)
            pairs.add((a, b))
        nn = nb[:Kt]
        for a in range(len(nn)):
            for b in range(a + 1, len(nn)):
                tris.add(tuple(sorted((i, nn[a], nn[b]))))
    for a, b in pairs:
        m.addConstr(x[a, b] + x[b, a] <= 1)
    if n > 3:
        for a, b, d in tris:
            m.addConstr(x[a, b] + x[b, a] + x[a, d] + x[d, a] + x[b, d] + x[d, b] <= 2)
