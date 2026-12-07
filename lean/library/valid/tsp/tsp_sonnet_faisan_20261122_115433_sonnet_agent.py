"""
Library entry tsp_sonnet_faisan_20261122_115433_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_sonnet_faisan_20261122_115433_sonnet_agent.lean (same folder). Source: tsp_sonnet_faisan_20261122_115433_sonnet_agent.

IDEA: I start from Parent 2, the better scorer, and keep its subtour, Desrochers–Laporte (DL) and depot rows, as well as its lifted lower row u[i] >= 3 - x[1,i] + (n-3)*x[i,1]. The only difference between the parents is the upper depot row on u. I use Parent 1's tighter row u[i] <= n-1 + x[i,1] - (n-3)*x[1,i] for the cities closest to the depot, where depot arcs are most likely to be fractional and the tightening should help most. For all other cities I keep Parent 2's lighter row u[i] <= n - (n-2)*x[1,i]. Both rows are valid. If i is first, u=2 and the right-hand side is at least 2. If i is last, u=n and the right-hand side is n. Otherwise u <= n-1. The row count is the same as in Parent 2, so the LPs stay light.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, n = m._x, m._n
u = m._u
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j), name="two_cycle")
if n >= 6:
    seen_s = set()
    for i in range(2, n + 1):
        S = [i]
        cand = [j for j in range(2, n + 1) if j != i]
        while len(S) < 5 and cand:
            best = min(cand, key=lambda j: sum(c[j, p] for p in S))
            S.append(best)
            cand.remove(best)
            if len(S) in (3, 4, 5):
                key = frozenset(S)
                if key in seen_s:
                    continue
                seen_s.add(key)
                T = list(S)
                m.addConstr(gp.quicksum(x[p, q] for p in T for q in T if p != q) <= len(T) - 1)
        near = sorted((j for j in range(2, n + 1) if j != i), key=lambda j: c[i, j])
        T = [i] + near[:2]
        key = frozenset(T)
        if key not in seen_s:
            seen_s.add(key)
            m.addConstr(gp.quicksum(x[p, q] for p in T for q in T if p != q) <= len(T) - 1)
    dl_done = set()
    for i in range(2, n + 1):
        near = sorted((j for j in range(2, n + 1) if j != i), key=lambda j: c[i, j])[:4]
        for j in near:
            for (a, b) in ((i, j), (j, i)):
                if (a, b) in dl_done:
                    continue
                dl_done.add((a, b))
                m.addConstr(u[a] - u[b] + (n - 1) * x[a, b] + (n - 3) * x[b, a] <= n - 2)
    dn = sorted(range(2, n + 1), key=lambda j: c[1, j])[:4]
    close_set = set(sorted(range(2, n + 1), key=lambda j: c[1, j] + c[j, 1])[:max(4, n // 5)])
    for i in range(2, n + 1):
        if i in close_set:
            m.addConstr(u[i] <= n - 1 + x[i, 1] - (n - 3) * x[1, i])
        else:
            m.addConstr(u[i] <= n - (n - 2) * x[1, i])
        m.addConstr(u[i] >= 3 - x[1, i] + (n - 3) * x[i, 1])
    for a, b in itertools.combinations(dn, 2):
        T = [1, a, b]
        m.addConstr(gp.quicksum(x[p, q] for p in T for q in T if p != q) <= 2)
    S = [1]
    cand = list(range(2, n + 1))
    while len(S) < 4 and cand:
        best = min(cand, key=lambda j: sum(c[j, p] for p in S))
        S.append(best)
        cand.remove(best)
    if len(S) == 4 and 4 <= n - 1:
        m.addConstr(gp.quicksum(x[p, q] for p in S for q in S if p != q) <= 3)
