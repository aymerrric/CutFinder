"""
Library entry tsp_muse-spark-1.3-contributor-sample_kamiche_20261122_165810_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_muse-spark-1.3-contributor-sample_kamiche_20261122_165810_sonnet_agent.lean (same folder). Source: tsp_muse-spark-1.3-contributor-sample_kamiche_20261122_165810_sonnet_agent.

IDEA: DFJ subtour elimination restricted to nearest-neighbour clusters: any feasible tour must leave and re-enter every proper subset S, so sum_{i in S,j in S} x[i,j] <= |S|-1 is valid for all instances; the MTZ LP is essentially the assignment relaxation and on Euclidean instances its cheapest fractional subtours are 2-,3-,4-,5-cycles among geographically close cities, so forbidding only those sets selected by the cost matrix lifts the root bound almost as much as full DFJ but with only O(n) very sparse rows, keeping every LP fast.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
n = m._n
seen2 = set()
seenS = set()
for i in range(1, n + 1):
    nbrs = sorted((j for j in range(1, n + 1) if j != i), key=lambda j: c[i, j])
    if n > 2:
        for j in nbrs[:5]:
            a, b = (i, j) if i < j else (j, i)
            if (a, b) not in seen2:
                seen2.add((a, b))
                m.addConstr(x[a, b] + x[b, a] <= 1, name="sec2")
    for k in (3, 4, 5):
        if n <= k:
            continue
        S = tuple(sorted([i] + nbrs[:k - 1]))
        if S in seenS:
            continue
        seenS.add(S)
        m.addConstr(gp.quicksum(x[a, b] for a in S for b in S if a != b) <= len(S) - 1, name=f"sec{k}")
