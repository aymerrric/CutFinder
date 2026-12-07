"""
Library entry tsp_muse-spark-1.3-contributor_ablette_20261113_210646_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_muse-spark-1.3-contributor_ablette_20261113_210646_sonnet_agent.lean (same folder). Source: tsp_muse-spark-1.3-contributor_ablette_20261113_210646_sonnet_agent.

IDEA: Intersection of the common core max 1-tree/incident bound, dense Bi incident bounds, successor-conditioned in/out bounds, depot-coupled MTZ and cheap-star DFJ, merging the free strengths: Parent-2 stronger global max(sumBi/2,sOut,sIn,MST+B1) at no extra size, and Parent-2 de-duplicated bidirectional Desrochers-Laporte with redundant 2-cycles skipped, extended to Parent-1 broader K=5 coverage. Depot couplings u[i]+(n-2)x[1,i]<=n, u[i]+x[1,i]>=3, u[i]-(n-2)x[i,1]>=2, u[i]-x[i,1]<=n-1 fix u=2/n when incident to depot, DFJ x(S)<=|S|-1 on triples from 4 nearest, quads from 3 nearest and quints from 4 nearest ban cheap fractional cycles, DL u[a]-u[b]+n x[a,b]+(n-2)x[b,a]<=n-1 is valid lifted MTZ implying x[a,b]+x[b,a]<=1, Bi/conditional hold because predecessor differs from successor, global max lower-bounds any tour; one global plus O(n) light rows tighten LP bound and u while removing duplicate 2-cycles.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
n = m._n
if n >= 3:
    out_sorted = {}
    in_sorted = {}
    B = {}
    Bsum = 0.0
    sOut = 0.0
    sIn = 0.0
    for i in range(1, n + 1):
        outs = sorted(((c[i, j], j) for j in range(1, n + 1) if j != i))
        ins = sorted(((c[j, i], j) for j in range(1, n + 1) if j != i))
        out_sorted[i] = outs
        in_sorted[i] = ins
        sOut += outs[0][0]
        sIn += ins[0][0]
        if outs[0][1] != ins[0][1]:
            Bi = outs[0][0] + ins[0][0]
        else:
            b1 = outs[0][0] + ins[1][0]
            b2 = outs[1][0] + ins[0][0]
            Bi = b1 if b1 < b2 else b2
        B[i] = Bi
        Bsum += Bi
    INF = float('inf')
    mst = 0.0
    in_tree = [False] * (n + 1)
    best = [INF] * (n + 1)
    in_tree[2] = True
    for j in range(3, n + 1):
        a = c[2, j]
        b = c[j, 2]
        best[j] = a if a < b else b
    for _ in range(n - 2):
        umin = -1
        umin_v = INF
        for j in range(2, n + 1):
            if not in_tree[j] and best[j] < umin_v:
                umin_v = best[j]
                umin = j
        if umin == -1:
            break
        in_tree[umin] = True
        mst += umin_v
        for j in range(2, n + 1):
            if not in_tree[j]:
                a = c[umin, j]
                b = c[j, umin]
                w = a if a < b else b
                if w < best[j]:
                    best[j] = w
    lower = Bsum / 2.0
    if sOut > lower:
        lower = sOut
    if sIn > lower:
        lower = sIn
    cand = mst + B[1]
    if cand > lower:
        lower = cand
    m.addConstr(x.prod(c) >= lower, name="global_cost")
    for i in range(1, n + 1):
        m.addConstr(gp.quicksum(c[i, j] * x[i, j] for j in range(1, n + 1) if j != i) + gp.quicksum(c[j, i] * x[j, i] for j in range(1, n + 1) if j != i) >= B[i], name=f"inc_{i}")
    for i in range(1, n + 1):
        ins = in_sorted[i]
        outs = out_sorted[i]
        ins0c, ins0n = ins[0][0], ins[0][1]
        ins1c = ins[1][0]
        outs0c, outs0n = outs[0][0], outs[0][1]
        outs1c = outs[1][0]
        m.addConstr(gp.quicksum(c[j, i] * x[j, i] for j in range(1, n + 1) if j != i) >= gp.quicksum((ins0c if j != ins0n else ins1c) * x[i, j] for j in range(1, n + 1) if j != i), name=f"condIn_{i}")
        m.addConstr(gp.quicksum(c[i, j] * x[i, j] for j in range(1, n + 1) if j != i) >= gp.quicksum((outs0c if j != outs0n else outs1c) * x[j, i] for j in range(1, n + 1) if j != i), name=f"condOut_{i}")
    for i in range(2, n + 1):
        m.addConstr(u[i] + (n - 2) * x[1, i] <= n, name=f"depU1_{i}")
        m.addConstr(u[i] + x[1, i] >= 3, name=f"depL1_{i}")
        m.addConstr(u[i] - (n - 2) * x[i, 1] >= 2, name=f"depL2_{i}")
        m.addConstr(u[i] - x[i, 1] <= n - 1, name=f"depU2_{i}")
    if n >= 4:
        seen3 = set()
        for i in range(1, n + 1):
            nn = [j for _, j in out_sorted[i][:4]]
            if len(nn) < 2:
                continue
            for a in range(len(nn)):
                for b in range(a + 1, len(nn)):
                    key = tuple(sorted((i, nn[a], nn[b])))
                    if key not in seen3:
                        seen3.add(key)
                        a1, a2, a3 = key
                        m.addConstr(x[a1, a2] + x[a2, a1] + x[a1, a3] + x[a3, a1] + x[a2, a3] + x[a3, a2] <= 2, name=f"tri_{a1}_{a2}_{a3}")
    if n >= 5:
        seen4 = set()
        for i in range(1, n + 1):
            nn = [j for _, j in out_sorted[i][:3]]
            if len(nn) < 3:
                continue
            key = tuple(sorted([i] + nn[:3]))
            if len(key) == 4 and key not in seen4:
                seen4.add(key)
                a1, a2, a3, a4 = key
                m.addConstr(x[a1, a2] + x[a2, a1] + x[a1, a3] + x[a3, a1] + x[a1, a4] + x[a4, a1] + x[a2, a3] + x[a3, a2] + x[a2, a4] + x[a4, a2] + x[a3, a4] + x[a4, a3] <= 3, name=f"quad_{a1}_{a2}_{a3}_{a4}")
    if n >= 6:
        seen5 = set()
        for i in range(1, n + 1):
            nn = [j for _, j in out_sorted[i][:4]]
            if len(nn) < 4:
                continue
            key = tuple(sorted([i] + nn[:4]))
            if len(key) == 5 and key not in seen5:
                seen5.add(key)
                a1, a2, a3, a4, a5 = key
                m.addConstr(x[a1, a2] + x[a2, a1] + x[a1, a3] + x[a3, a1] + x[a1, a4] + x[a4, a1] + x[a1, a5] + x[a5, a1] + x[a2, a3] + x[a3, a2] + x[a2, a4] + x[a4, a2] + x[a2, a5] + x[a5, a2] + x[a3, a4] + x[a4, a3] + x[a3, a5] + x[a5, a3] + x[a4, a5] + x[a5, a4] <= 4, name=f"quint_{a1}_{a2}_{a3}_{a4}_{a5}")
    dl_covered = set()
    Kdl = 5 if n - 1 >= 5 else n - 1
    for i in range(2, n + 1):
        for _, j in out_sorted[i][:Kdl]:
            if j == 1:
                continue
            a, b = (i, j) if i < j else (j, i)
            if (a, b) in dl_covered:
                continue
            dl_covered.add((a, b))
            m.addConstr(u[a] - u[b] + n * x[a, b] + (n - 2) * x[b, a] <= n - 1, name=f"dl_{a}_{b}")
            m.addConstr(u[b] - u[a] + n * x[b, a] + (n - 2) * x[a, b] <= n - 1, name=f"dl_{b}_{a}")
    K2 = 5 if n - 1 >= 5 else n - 1
    done2 = set()
    for i in range(1, n + 1):
        for _, j in out_sorted[i][:K2]:
            a, b = (i, j) if i < j else (j, i)
            if (a, b) in done2:
                continue
            done2.add((a, b))
            if (a, b) in dl_covered:
                continue
            m.addConstr(x[a, b] + x[b, a] <= 1, name=f"two_{a}_{b}")
