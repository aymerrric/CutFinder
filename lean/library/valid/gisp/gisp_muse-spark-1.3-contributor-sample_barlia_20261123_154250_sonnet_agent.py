"""
Library entry gisp_muse-spark-1.3-contributor-sample_barlia_20261123_154250_sonnet_agent: claim valid, problem gisp.
Lean proof: gisp_muse-spark-1.3-contributor-sample_barlia_20261123_154250_sonnet_agent.lean (same folder). Source: gisp_muse-spark-1.3-contributor-sample_barlia_20261123_154250_sonnet_agent.

IDEA: For any set S that is a clique in the union of permanent and removable edges, any feasible integer support T in S must be permanent-independent and therefore pairwise removable, so at least |T|(|T|-1)/2 removable y's are forced to 1; hence w*sum_S x - c*sum_{R(S)} y <= max_{k<=a} w*k-c*k(k-1)/2 where a is the permanent independence number of S, which holds for every feasible integer point and never cuts an optimum. With w>>c this cannot be fixed by cheaply raising y, so at the LP point x=0.5,y=0 large union cliques with tiny a are deeply violated and force x down, sharply raising the dual bound; greedily growing one maximal union clique per node gives O(n) such rows with large violation, complementing Gurobi's permanent-only clique cuts while staying very light.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
y = m._y
nodes = m._nodes
weight = m._weight
cost = m._cost
perm_set = set(m._permanent)
rem_set = set(m._removable)
adj = {v: set() for v in nodes}
for (i, j) in m._permanent:
    adj[i].add(j)
    adj[j].add(i)
for (i, j) in m._removable:
    adj[i].add(j)
    adj[j].add(i)
order = sorted(nodes, key=lambda u: len(adj[u]), reverse=True)
seen = set()
all_cliques = []
for s in order:
    cand = set(adj[s])
    clique = [s]
    while cand:
        mv = None
        mb = -1
        for u in cand:
            b = len(adj[u] & cand)
            if b > mb:
                mb = b
                mv = u
        clique.append(mv)
        cand.intersection_update(adj[mv])
    if len(clique) < 3:
        continue
    key = frozenset(clique)
    if key in seen:
        continue
    seen.add(key)
    all_cliques.append(clique)
for Clist in all_cliques:
    s = len(Clist)
    a = 0
    for k in range(s, 0, -1):
        found = False
        for comb in itertools.combinations(Clist, k):
            ok = True
            for ii in range(k):
                ai = comb[ii]
                for jj in range(ii + 1, k):
                    bj = comb[jj]
                    u = ai if ai < bj else bj
                    v = bj if ai < bj else ai
                    if (u, v) in perm_set:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                a = k
                found = True
                break
        if found:
            break
    alpha = 0
    for k in range(a + 1):
        val = weight * k - cost * k * (k - 1) // 2
        if val > alpha:
            alpha = val
    if weight * s <= 2 * alpha:
        continue
    rems = []
    for ii in range(s):
        for jj in range(ii + 1, s):
            ai = Clist[ii]
            bj = Clist[jj]
            u = ai if ai < bj else bj
            v = bj if ai < bj else ai
            if (u, v) in rem_set:
                rems.append((u, v))
    if not rems:
        continue
    m.addConstr(weight * gp.quicksum(x[i] for i in Clist) - cost * gp.quicksum(y[e] for e in rems) <= alpha)
