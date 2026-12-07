"""
Library entry best_muse_cut_opus_agent: claim valid, problem tsp.
Lean proof: best_muse_cut_opus_agent.lean (same folder). Source: best_muse_cut_opus_agent.

IDEA: Crossover keeps the least-risky strong parts of each parent and drops the costly weak parts: pruned single-commodity flow with depot outflow n-1, balance inflow-outflow 1, zero return to depot, caps only off-depot with M2=n-2 and depot equality f[1,j]=(n-1)x[1,j] from Parent 1, third-cheapest conditional out/in lifts and assignment-star bound from Parent 1, full depot 2-cycle bans for all j from Parent 2, top-2 by in+out cost lifted Desrochers-Laporte pairs from Parent 2, deduplicated neighbour DFJ triples and every-other-centre quads and max of star/1-tree/2-matching global from both, dropping Parent 2 u-permutation sum and successor/predecessor rows and dropping Parent 1 third-neighbour DL and partial depot bans. All are tour facts — flow must saturate the depot arc and drop 1 per city with last arc 0, out/in minima with distinct predecessor/successor, at most |S|-1 arcs in S, DL case analysis, star/tree/matching underestimate any tour — so no integer tour is cut but fractional x must carry flow and cost with only O(n) rows beyond flow caps, tightening the lower bound per unit work.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
n = m._n
if n == 2:
    m.addConstr(gp.quicksum(c[i, j] * x[i, j] for (i, j) in x.keys()) >= c[1, 2] + c[2, 1], name="hxx_global2")
else:
    f = m.addVars(x.keys(), lb=0.0, ub=n - 1, vtype=GRB.CONTINUOUS, name="hxxflow")
    m.update()
    for k in range(2, n + 1):
        f[k, 1].UB = 0.0
    m.addConstr(f.sum(1, "*") == n - 1, name="hxx_depot")
    m.addConstrs((f.sum("*", k) - f.sum(k, "*") == 1 for k in range(2, n + 1)), name="hxx_bal")
    M2 = n - 2
    m.addConstrs((f[i, j] <= M2 * x[i, j] for (i, j) in x.keys() if i != 1 and j != 1), name="hxx_cap")
    m.addConstrs((f[1, j] == (n - 1) * x[1, j] for j in range(2, n + 1)), name="hxx_depot_eq")
    near = [None] * (n + 1)
    tot = 0.0
    INF = float('inf')
    for i in range(1, n + 1):
        o1 = INF; o2 = INF; o3 = INF; oj1 = -1; oj2 = -1
        q1 = INF; q2 = INF; q3 = INF; qj1 = -1; qj2 = -1
        cand = []
        for j in range(1, n + 1):
            if j == i:
                continue
            co = c[i, j]
            ci = c[j, i]
            if co < o1:
                o3 = o2; o2 = o1; o1 = co; oj2 = oj1; oj1 = j
            elif co < o2:
                o3 = o2; o2 = co; oj2 = j
            elif co < o3:
                o3 = co
            if ci < q1:
                q3 = q2; q2 = q1; q1 = ci; qj2 = qj1; qj1 = j
            elif ci < q2:
                q3 = q2; q2 = ci; qj2 = j
            elif ci < q3:
                q3 = ci
            cand.append((co + ci, j))
        cand.sort()
        near[i] = [jj for _, jj in cand[:3]]
        if o3 < INF:
            m.addConstr(gp.quicksum(c[i, j] * x[i, j] for j in range(1, n + 1) if j != i) >= o3 - (o3 - o1) * x[i, oj1] - (o3 - o2) * x[i, oj2], name=f"hxxout_{i}")
        else:
            m.addConstr(gp.quicksum(c[i, j] * x[i, j] for j in range(1, n + 1) if j != i) >= o2 - (o2 - o1) * x[i, oj1], name=f"hxxout_{i}")
        if q3 < INF:
            m.addConstr(gp.quicksum(c[j, i] * x[j, i] for j in range(1, n + 1) if j != i) >= q3 - (q3 - q1) * x[qj1, i] - (q3 - q2) * x[qj2, i], name=f"hxxin_{i}")
        else:
            m.addConstr(gp.quicksum(c[j, i] * x[j, i] for j in range(1, n + 1) if j != i) >= q2 - (q2 - q1) * x[qj1, i], name=f"hxxin_{i}")
        if oj1 != qj1:
            bound = o1 + q1
        else:
            a1 = o1 + q2
            a2 = o2 + q1
            bound = a1 if a1 < a2 else a2
        tot += bound
    for jj in range(2, n + 1):
        m.addConstr(u[jj] + (n - 2) * x[1, jj] <= n, name=f"hxxdep_out_{jj}")
        m.addConstr(u[jj] - (n - 2) * x[jj, 1] >= 2, name=f"hxxdep_in_{jj}")
    for i in range(2, n + 1):
        for j in near[i]:
            if j == 1 or j == i:
                continue
            m.addConstr(f[i, j] >= x[i, j], name=f"hxxlow_{i}_{j}")
    for jj in range(2, n + 1):
        m.addConstr(x[1, jj] + x[jj, 1] <= 1, name=f"hxx2c_{jj}")
    seen = set()
    for i in range(1, n + 1):
        for j in near[i][:2]:
            a, b = (i, j) if i < j else (j, i)
            if a == b or (a, b) in seen:
                continue
            seen.add((a, b))
            if a != 1:
                m.addConstr(u[a] - u[b] + (n - 1) * x[a, b] + (n - 3) * x[b, a] <= n - 2, name=f"hxxdl_{a}_{b}_a")
                m.addConstr(u[b] - u[a] + (n - 1) * x[b, a] + (n - 3) * x[a, b] <= n - 2, name=f"hxxdl_{a}_{b}_b")
    if n >= 4:
        seen3 = set()
        for i in range(1, n + 1):
            nb = near[i]
            if len(nb) < 2:
                continue
            S = tuple(sorted((i, nb[0], nb[1])))
            if len(set(S)) != 3 or S in seen3:
                continue
            seen3.add(S)
            a, b, d = S
            m.addConstr(x[a, b] + x[b, a] + x[a, d] + x[d, a] + x[b, d] + x[d, b] <= 2, name=f"hxxdfj3_{a}_{b}_{d}")
    if n > 4:
        seen4 = set()
        for idx, i in enumerate(range(1, n + 1)):
            if idx % 2 == 1:
                continue
            S = tuple(sorted([i] + near[i]))
            if len(set(S)) != 4 or S in seen4:
                continue
            seen4.add(S)
            m.addConstr(gp.quicksum(x[a, b] for a in S for b in S if a != b) <= 3, name=f"hxxdfj4_{S[0]}_{S[1]}_{S[2]}_{S[3]}")
    bnd_star = 0.5 * tot
    par = list(range(n + 1))
    def find(a):
        while par[a] != a:
            par[a] = par[par[a]]
            a = par[a]
        return a
    ed = []
    for ii in range(2, n + 1):
        for jj in range(ii + 1, n + 1):
            w = c[ii, jj] if c[ii, jj] < c[jj, ii] else c[jj, ii]
            ed.append((w, ii, jj))
    ed.sort(key=lambda e: e[0])
    mst = 0.0
    cnt = 0
    for w, ii, jj in ed:
        ri = find(ii); rj = find(jj)
        if ri != rj:
            par[ri] = rj
            mst += w
            cnt += 1
            if cnt == n - 2:
                break
    w1 = INF; w2 = INF
    for jj in range(2, n + 1):
        w = c[1, jj] if c[1, jj] < c[jj, 1] else c[jj, 1]
        if w < w1:
            w2 = w1; w1 = w
        elif w < w2:
            w2 = w
    bnd_tree = mst + w1 + w2
    twosum = 0.0
    for ii in range(1, n + 1):
        a1 = INF; a2 = INF
        for jj in range(1, n + 1):
            if jj == ii:
                continue
            w = c[ii, jj] if c[ii, jj] < c[jj, ii] else c[jj, ii]
            if w < a1:
                a2 = a1; a1 = w
            elif w < a2:
                a2 = w
        twosum += a1 + a2
    bnd_match = twosum * 0.5
    bnd = bnd_star if bnd_star > bnd_tree else bnd_tree
    if bnd_match > bnd:
        bnd = bnd_match
    m.addConstr(gp.quicksum(c[i, j] * x[i, j] for (i, j) in x.keys()) >= bnd, name="hxxglobal")
