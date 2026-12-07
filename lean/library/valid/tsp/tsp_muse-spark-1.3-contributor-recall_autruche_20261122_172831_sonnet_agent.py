"""
Library entry tsp_muse-spark-1.3-contributor-recall_autruche_20261122_172831_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_muse-spark-1.3-contributor-recall_autruche_20261122_172831_sonnet_agent.lean (same folder). Source: tsp_muse-spark-1.3-contributor-recall_autruche_20261122_172831_sonnet_agent.

IDEA: The Dantzig-Fulkerson-Johnson subtour inequalities state that any Hamiltonian cycle must leave every proper subset S and re-enter it, so it can use at most |S|-1 internal arcs: sum_{i,j in S} x[i,j] <= |S|-1. For |S|=2 this is x[i,j]+x[j,i] <= 1 and for |S|=3 this is the sum of the 6 internal arcs <= 2, which cuts off the fractional 2-cycles and directed 3-cycles that dominate the assignment/MTZ LP on symmetric Euclidean data. To keep the model light only sets of close cities are added, namely for each city its K=10 nearest neighbours by c and all pairs/triples among them, which is a subset of valid DFJ inequalities with O(n*K^2) very sparse rows and captures the cheap subtours the LP favours.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
n = m._n
K = 10
if n > 2:
    K0 = K if K < n else n - 1
    cities = range(1, n + 1)
    neigh = {}
    for i in cities:
        neigh[i] = sorted((j for j in cities if j != i), key=lambda j, i=i: c[i, j])[:K0]
    seen2 = set()
    for i in cities:
        for j in neigh[i]:
            a, b = (i, j) if i < j else (j, i)
            if (a, b) not in seen2:
                seen2.add((a, b))
                m.addConstr(x[a, b] + x[b, a] <= 1)
    if n > 3:
        seen3 = set()
        for i in cities:
            Ni = neigh[i]
            ln = len(Ni)
            for a in range(ln):
                for bb in range(a + 1, ln):
                    t = tuple(sorted((i, Ni[a], Ni[bb])))
                    if t not in seen3:
                        seen3.add(t)
                        ii, jj, kk = t
                        m.addConstr(x[ii, jj] + x[jj, ii] + x[ii, kk] + x[kk, ii] + x[jj, kk] + x[kk, jj] <= 2)
