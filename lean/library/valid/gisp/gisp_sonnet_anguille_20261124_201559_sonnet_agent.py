"""
Library entry gisp_sonnet_anguille_20261124_201559_sonnet_agent: claim valid, problem gisp.
Lean proof: gisp_sonnet_anguille_20261124_201559_sonnet_agent.lean (same folder). Source: gisp_sonnet_anguille_20261124_201559_sonnet_agent.

IDEA: Keep the same two-pass clique construction and the tangent rows y(K) >= t*s - t(t+1)/2, where s = sum of x over K. The rows are valid because the chosen nodes of K must be pairwise joined by removed edges, so y(K) >= s(s-1)/2, and each tangent lies below this convex function at integer s. The lift adds the steepest tangent, t = k-1, for every mixed clique of size k >= 3. This row is exact at s = k-1 and s = k, so for k = 3 it completes the integer hull of y(K) >= C(s,2) in (s, y). For larger k it cuts the fractional points with high x-mass, which the mid-range tangents (t = k/2, k/3) miss. The original t values are kept, so the idea is unchanged, and only one extra row is added per clique.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, y = m._x, m._y
nodes = list(m._nodes)
rem_set = set(m._removable)
adj = {v: set() for v in nodes}
padj = {v: set() for v in nodes}
for (a, b) in m._permanent:
    adj[a].add(b); adj[b].add(a)
    padj[a].add(b); padj[b].add(a)
for (a, b) in m._removable:
    adj[a].add(b); adj[b].add(a)
seen = set()
for v in sorted(nodes, key=lambda u: -len(padj[u])):
    clique = [v]
    cand = set(padj[v])
    while cand:
        best = max(sorted(cand), key=lambda u: len(padj[u] & cand))
        clique.append(best)
        cand = (cand & padj[best]) - {best}
    if len(clique) < 3:
        continue
    key = frozenset(clique)
    if key in seen:
        continue
    seen.add(key)
    m.addConstr(gp.quicksum(x[u] for u in clique) <= 1)
order = sorted(nodes, key=lambda u: -len(adj[u]))
half = len(order) // 2
seeds = order[:half + 1] + order[-(len(order) // 4):] if len(order) >= 4 else order
for v in seeds:
    clique = [v]
    cset = {v}
    cand = set(adj[v])
    while cand:
        best = max(sorted(cand), key=lambda u: (len(padj[u] & cset), len(cand & adj[u])))
        clique.append(best)
        cset.add(best)
        cand = (cand & adj[best]) - cset
    if len(clique) < 3:
        continue
    key = frozenset(clique)
    if key in seen:
        continue
    seen.add(key)
    ys = []
    for a in range(len(clique)):
        for b in range(a + 1, len(clique)):
            e = (min(clique[a], clique[b]), max(clique[a], clique[b]))
            if e in rem_set:
                ys.append(y[e])
    sx = gp.quicksum(x[u] for u in clique)
    if not ys:
        m.addConstr(sx <= 1)
    else:
        ysum = gp.quicksum(ys)
        k = len(clique)
        ts = {1, k - 1}
        if k >= 4:
            ts.add(max(1, k // 2))
        if k >= 6:
            ts.add(max(1, int(round(k / 3.0))))
        for t in sorted(ts):
            m.addConstr(ysum >= t * sx - (t * (t + 1)) // 2)
