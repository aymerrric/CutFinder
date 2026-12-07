"""
Library entry gisp_sonnet_ablette_20261124_010519_sonnet_agent: claim valid, problem gisp.
Lean proof: gisp_sonnet_ablette_20261124_010519_sonnet_agent.lean (same folder). Source: gisp_sonnet_ablette_20261124_010519_sonnet_agent.

IDEA: This keeps the y-lifted edge-star rows, capped at n and ranked by gain. For a permanent edge (i,j) with common permanent neighbours C, partitioned into cliques of the permanent-plus-removable graph, the row is Σ_C x − Σ_{removable pairs inside the cliques} y + θ(x_i+x_j) ≤ θ. If x_i or x_j is 1, every node in C is 0. Otherwise each clique contributes at most 1, because t chosen nodes need C(t,2) removals and t − C(t,2) ≤ 1. The earlier clique-partition rows seem to have lowered fitness, since the best run used the edge-star rows alone. So I now add them only for cliques of size at least 7, which are rare and strong, and limit them to at most n/4 rows. This should keep the model light while still tightening the LP where cliques are large.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, y = m._x, m._y
rem = set(m._removable)
perm = list(m._permanent)
adjA = {i: set() for i in m._nodes}
adjP = {i: set() for i in m._nodes}
for (a, b) in perm:
    adjA[a].add(b); adjA[b].add(a)
    adjP[a].add(b); adjP[b].add(a)
for (a, b) in rem:
    adjA[a].add(b); adjA[b].add(a)

_cands = []
for (i, j) in perm:
    C = adjP[i] & adjP[j]
    if len(C) < 3:
        continue
    order = sorted(C, key=lambda v: (-len(adjA[v] & C), v))
    cliques = []
    for v in order:
        for c in cliques:
            if all(u in adjA[v] for u in c):
                c.append(v)
                break
        else:
            cliques.append([v])
    theta = len(cliques)
    gain = len(C) - theta
    if gain >= 2:
        _cands.append((gain, i, j, cliques))
_cands.sort(key=lambda t: (-t[0], t[1], t[2]))
for (gain, i, j, cliques) in _cands[:len(m._nodes)]:
    theta = len(cliques)
    ys = []
    mem = []
    for c in cliques:
        mem.extend(c)
        for a in range(len(c)):
            for b in range(a + 1, len(c)):
                p = (min(c[a], c[b]), max(c[a], c[b]))
                if p in rem:
                    ys.append(y[p])
    m.addConstr(gp.quicksum(x[v] for v in mem) - gp.quicksum(ys)
                + theta * (x[i] + x[j]) <= theta,
                name=f"edge_star_{i}_{j}")

_assigned = set()
_seen = set()
_cnt = 0
_maxc = max(1, len(m._nodes) // 4)
_byDeg = sorted(m._nodes, key=lambda u: (-len(adjA[u]), u))
for v in _byDeg:
    if _cnt >= _maxc:
        break
    if v in _assigned:
        continue
    K = [v]
    cand = set(u for u in adjA[v] if u not in _assigned)
    while cand:
        w = max(sorted(cand), key=lambda u: len(adjA[u] & cand))
        K.append(w)
        cand &= adjA[w]
    for w in K:
        _assigned.add(w)
    if len(K) < 7:
        continue
    Kset = set(K)
    for w in _byDeg:
        if w in Kset:
            continue
        if all(u in adjA[w] for u in K):
            K.append(w)
            Kset.add(w)
    key = frozenset(K)
    if key in _seen:
        continue
    _seen.add(key)
    ysK = []
    for a in range(len(K)):
        for b in range(a + 1, len(K)):
            p = (min(K[a], K[b]), max(K[a], K[b]))
            if p in rem:
                ysK.append(y[p])
    m.addConstr(gp.quicksum(x[j] for j in K) - gp.quicksum(ysK) <= 1,
                name=f"part_clique_{v}")
    _cnt += 1
