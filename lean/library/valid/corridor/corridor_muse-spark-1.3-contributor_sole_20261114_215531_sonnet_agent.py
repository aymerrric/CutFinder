"""
Library entry corridor_muse-spark-1.3-contributor_sole_20261114_215531_sonnet_agent: claim valid, problem corridor.
Lean proof: corridor_muse-spark-1.3-contributor_sole_20261114_215531_sonnet_agent.lean (same folder). Source: corridor_muse-spark-1.3-contributor_sole_20261114_215531_sonnet_agent.

IDEA: Crossover keeping the safe sparse core of both parents: max-over-reserves cheapest-path fixing from Parent 2 (any feasible connected set containing v contains an r-v path for every reserve r, so with non-negative costs its node-cost lower-bounds the budget, hence max exceeding budget fixes x[v]=0), per-arc flow-out f[i,j]<=n*x[i] from Parent 2 (integer flow into an unbought node is 0 so outflow is 0 by balance, cutting fractional transit), inner Steiner rings k=1 from Parent 2 (any c-root path with hop-distance>1 must use layer 2 by |d(u)-d(w)|<=1), plus reserve-neighbour rows, root distance lower bound y>=Lmax and hop rows y>=(d+1)*x[v] for a few far high-utility nodes and two-layer 2*x[v]<=sum(N)+sum(D) from Parent 1 (v in a connected set with root needs a selected neighbour, and a root-v path leaving B={v}∪N(v) must use D=N(B)\B), plus the shared cheapest-count cardinality y<=Ucnt and one minimal density-ordered knapsack cover with mandatory-cost remainder. All are valid connected-subgraph/knapsack bounds, limited to O(|A|)+O(1) sparse rows to fix far cells, force connectivity near reserves, bound packing and raise the LP lower bound without dense families.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
f = m._f
y = m._y
nodes = list(m._nodes)
edges = list(m._edges)
reserves = list(m._reserves)
cost = m._cost
utility = m._utility
budget = float(m._budget)
n = len(nodes)
rset = set(reserves)
uniqR = list(dict.fromkeys(reserves))
root = reserves[0]
adj = {v: [] for v in nodes}
for (i, j) in edges:
    if i in adj and j in adj:
        adj[i].append(j)
        adj[j].append(i)
ccost = {v: float(cost[v]) for v in nodes}
uutil = {v: float(utility[v]) for v in nodes}
bval = float(budget)
# hop distances from each reserve (BFS)
dist_hop = {}
for c in uniqR:
    d = {c: 0}
    q = [c]
    qi = 0
    while qi < len(q):
        u = q[qi]
        qi += 1
        du = d[u] + 1
        for w in adj.get(u, []):
            if w not in d:
                d[w] = du
                q.append(w)
    dist_hop[c] = d
# Parent1: reserve neighbours
if len(set(reserves)) >= 2:
    for t in set(reserves):
        nbrs = adj.get(t, [])
        if len(nbrs) > 0:
            m.addConstr(gp.quicksum(x[u] for u in nbrs) >= 1)
# Parent1: global hop lower bound
d0 = dist_hop.get(root, {})
ok = True
Lmax = 1
for t in set(reserves):
    dd = d0.get(t, None)
    if dd is None:
        ok = False
        break
    if dd + 1 > Lmax:
        Lmax = dd + 1
if ok and Lmax > 1:
    m.addConstr(y >= Lmax)
# cost distances per reserve (Parent2 max) if non-negative
nonneg = True
for v in nodes:
    if ccost[v] < -1e-9:
        nonneg = False
        break
unreach = set()
dist_cost = {}
if nonneg:
    INF = float('inf')
    for r in uniqR:
        dist = {v: INF for v in nodes}
        dist[r] = 0.0
        remaining = set(nodes)
        while remaining:
            u = None
            best = INF
            for v in remaining:
                dv = dist[v]
                if dv < best:
                    best = dv
                    u = v
                    if best <= 0.0:
                        break
            if u is None or best > bval + 1e-9:
                break
            remaining.remove(u)
            bu = best
            for w in adj.get(u, []):
                if w in remaining:
                    nd = bu + ccost[w]
                    if nd < dist[w] - 1e-12:
                        dist[w] = nd
        dist_cost[r] = dist
    if len(dist_cost) > 0:
        for v in nodes:
            if v in rset:
                continue
            mx = -1.0
            for r in uniqR:
                dd = dist_cost[r].get(v, INF)
                if dd > mx:
                    mx = dd
            if mx > bval + 1e-9:
                unreach.add(v)
        for v in unreach:
            m.addConstr(x[v] == 0)
# Parent2: flow-out
m.addConstrs((f[i, j] <= n * x[i] for (i, j) in m._arcs if i not in unreach), name="flow_out")
# Parent2: inner rings k=1
for c in uniqR:
    d = dist_hop.get(c, {})
    if c == root:
        if all(d.get(t, 10 ** 9) <= 1 for t in set(reserves)):
            continue
    else:
        if d.get(root, 10 ** 9) <= 1:
            continue
    bnd = [v for v, dd in d.items() if dd == 2 and v not in unreach]
    if len(bnd) > 0:
        m.addConstr(gp.quicksum(x[v] for v in bnd) >= 1)
# shared cardinality y <= Ucnt on reachable set
if nonneg:
    allc = sorted([ccost[v] for v in nodes if v not in unreach])
    tot = 0.0
    Ucnt = 0
    for cv in allc:
        if tot + cv <= bval + 1e-9:
            tot += cv
            Ucnt += 1
        else:
            break
    if Ucnt < n - len(unreach):
        m.addConstr(y <= Ucnt)
    # shared minimal density cover with mandatory remainder
    mand = 0.0
    for t in set(reserves):
        mand += ccost.get(t, 0.0)
    rem = bval - mand
    if rem >= -1e-9:
        cand = [v for v in nodes if v not in rset and v not in unreach and ccost[v] > 1e-9]
        if len(cand) > 0:
            cand.sort(key=lambda v: (uutil[v] / ccost[v], uutil[v]), reverse=True)
            C = []
            tot2 = 0.0
            for v in cand:
                C.append(v)
                tot2 += ccost[v]
                if tot2 > rem + 1e-9:
                    break
            if tot2 > rem + 1e-9 and len(C) >= 2:
                while len(C) > 1:
                    mc = min(ccost[v] for v in C)
                    if tot2 - mc > rem + 1e-9:
                        for k2, vv in enumerate(C):
                            if abs(ccost[vv] - mc) < 1e-12:
                                del C[k2]
                                tot2 -= mc
                                break
                    else:
                        break
                if len(C) >= 2 and len(C) <= 40:
                    m.addConstr(gp.quicksum(x[v] for v in C) <= len(C) - 1)
# Parent1: hop rows + two-layer for top-utility far nodes
far = []
for v in nodes:
    if v in rset or v in unreach:
        continue
    dd = d0.get(v, None)
    if dd is None or dd < 2:
        continue
    far.append(v)
far.sort(key=lambda v: uutil[v], reverse=True)
H = far[:6]
for v in H:
    dd = d0.get(v, 0)
    m.addConstr(y >= (dd + 1) * x[v])
for v in H[:5]:
    Nv = adj.get(v, [])
    if len(Nv) == 0:
        m.addConstr(x[v] == 0)
        continue
    B = set([v])
    for nb in Nv:
        B.add(nb)
    if root in B:
        continue
    Dset = set()
    for b in B:
        for nb in adj.get(b, []):
            if nb not in B:
                Dset.add(nb)
    if len(Dset) == 0:
        m.addConstr(x[v] == 0)
    else:
        m.addConstr(2 * x[v] <= gp.quicksum(x[u] for u in Nv) + gp.quicksum(x[u] for u in Dset))
