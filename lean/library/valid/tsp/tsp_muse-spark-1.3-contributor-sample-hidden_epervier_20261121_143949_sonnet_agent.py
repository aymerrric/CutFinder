"""
Library entry tsp_muse-spark-1.3-contributor-sample-hidden_epervier_20261121_143949_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_muse-spark-1.3-contributor-sample-hidden_epervier_20261121_143949_sonnet_agent.lean (same folder). Source: tsp_muse-spark-1.3-contributor-sample-hidden_epervier_20261121_143949_sonnet_agent.

IDEA: Lifted MTZ plus cheap-subtour DFJ plus depot linking plus a 1-tree objective bound. Desrochers-Laporte u_i-u_j+n x_ij+(n-2)x_ji<=n-1 implies x_ij+x_ji<=1 and dominates MTZ, depot inequalities u_i+(n-2)x_1i<=n and u_i-(n-2)x_i1>=2 hold with equality when the depot arc is used, DFJ sum_S<=|S|-1 holds for every proper S, and min_1-tree with w=min directed costs is <= any tour, so all are valid; applied only to K cheapest neighbours and nearest 3- and 8-sets they cut off the fractional 2- and 3-cycles on cheap arcs that dominate the MTZ LP and tighten u, raising the root bound with <1.5k sparse rows plus one dense objective row so the LP stays fast.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
N = n
if N > 2:
    for i in range(2, N + 1):
        if (1, i) in x and (i, 1) in x:
            m.addConstr(x[1, i] + x[i, 1] <= 1)
    for i in range(2, N + 1):
        if (1, i) in x:
            m.addConstr(u[i] + (N - 2) * x[1, i] <= N)
        if (i, 1) in x:
            m.addConstr(u[i] - (N - 2) * x[i, 1] >= 2)
    K = 5
    pair_set = set()
    for i in range(2, N + 1):
        cand = []
        for j in range(2, N + 1):
            if j == i:
                continue
            if (i, j) in x and (j, i) in x:
                cand.append((c[i, j] + c[j, i], j))
        if cand:
            cand.sort()
            for _, j in cand[:K]:
                a = i if i < j else j
                b = j if i < j else i
                pair_set.add((a, b))
    for a, b in pair_set:
        m.addConstr(u[a] - u[b] + N * x[a, b] + (N - 2) * x[b, a] <= N - 1)
        m.addConstr(u[b] - u[a] + N * x[b, a] + (N - 2) * x[a, b] <= N - 1)
    seen3 = set()
    seenL = set()
    KL = 7
    for i in range(1, N + 1):
        outs = []
        for j in range(1, N + 1):
            if j == i:
                continue
            if (i, j) in x:
                outs.append((c[i, j], j))
        outs.sort()
        if len(outs) >= 2 and N > 3:
            s3key = tuple(sorted((i, outs[0][1], outs[1][1])))
            if s3key not in seen3:
                seen3.add(s3key)
                terms = []
                for p in s3key:
                    for q in s3key:
                        if p != q and (p, q) in x:
                            terms.append(x[p, q])
                if len(terms) > 2:
                    m.addConstr(gp.quicksum(terms) <= 2)
        if len(outs) >= KL and N > KL + 1:
            nodesL = [i] + [jj for _, jj in outs[:KL]]
            sLkey = tuple(sorted(nodesL))
            if sLkey not in seenL:
                seenL.add(sLkey)
                termsL = []
                for p in sLkey:
                    for q in sLkey:
                        if p != q and (p, q) in x:
                            termsL.append(x[p, q])
                if len(termsL) > len(sLkey) - 1:
                    m.addConstr(gp.quicksum(termsL) <= len(sLkey) - 1)
    edges = []
    for i in range(2, N + 1):
        for j in range(i + 1, N + 1):
            cij = c[i, j] if (i, j) in x else None
            cji = c[j, i] if (j, i) in x else None
            if cij is not None or cji is not None:
                if cij is None:
                    w = cji
                elif cji is None:
                    w = cij
                else:
                    w = cij if cij < cji else cji
                edges.append((w, i, j))
    edges.sort()
    parent = list(range(N + 1))
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    mst_cost = 0.0
    mst_edges = 0
    need = N - 2
    for w, i, j in edges:
        ri = find(i)
        rj = find(j)
        if ri != rj:
            parent[ri] = rj
            mst_cost += w
            mst_edges += 1
            if mst_edges == need:
                break
    if mst_edges == need:
        incident = []
        for j in range(2, N + 1):
            cij = c[1, j] if (1, j) in x else None
            cji = c[j, 1] if (j, 1) in x else None
            if cij is not None or cji is not None:
                if cij is None:
                    w = cji
                elif cji is None:
                    w = cij
                else:
                    w = cij if cij < cji else cji
                incident.append(w)
        incident.sort()
        if len(incident) >= 2:
            LB = mst_cost + incident[0] + incident[1]
            m.addConstr(x.prod(c) >= LB - 1e-6)
