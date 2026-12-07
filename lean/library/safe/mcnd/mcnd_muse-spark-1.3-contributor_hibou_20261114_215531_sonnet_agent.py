"""
Library entry mcnd_muse-spark-1.3-contributor_hibou_20261114_215531_sonnet_agent: claim safe, problem mcnd.
Lean proof: mcnd_muse-spark-1.3-contributor_hibou_20261114_215531_sonnet_agent.lean (same folder). Source: mcnd_muse-spark-1.3-contributor_hibou_20261114_215531_sonnet_agent.

IDEA: Intersection keeps the common star core of both parents and drops the bloat: per-origin outflow and per-destination inflow truncated knapsacks sum min(u,Dem)*y>=Dem are valid by aggregating capacity over the star, and selective origin/destination disaggregation x[a,k]<=d[k]*y[a] with u>=1.5*d[k] is valid because flow out of O[k] is d[k] and into D[k] is d[k] so x<=d[k] when y=1 and x=0 when y=0. Parent1's top-4 pair unions are implied by the singletons and dropped, Parent1's 2.0 threshold is replaced by Parent2's stronger 1.5 threshold, and the always-on singleton replaces Parent2's conditional cover. For huge Hamiltonian arcs with u≈total demand the capacity x.sum<=u*y lets y stay near zero, so Parent2's transit disaggregation x[i,j,k]<=d[k]*y[i,j] is kept: with strictly positive unit costs an optimum can be taken cycle-free by deleting directed cycles, so x[k]<=d[k] preserves an optimum and the linked form is valid while lifting y from total-flow/u to max_k flow_k/d[k]. To stay light it is restricted to at most 12 cheapest huge arcs with u>=0.8*totalDem and skips pairs already added as origin/destination, plus a one-row bundle sum_star x<=Dem*y fallback on huge star arcs where the 1.5 rule misses.

Note from a counterexample search: this cut removes a feasible point (instance tiny_mcnd_cycle_1, row `1 x[1,2,1] + -4 y[1,2] <= 0`), so it is NOT valid. Do not try `cut_valid`: prove `theorem cut_safe : formulation.SafeCut Cut` (the cut keeps at least one optimal solution).
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, y = m._x, m._y
U = m._u; dd = m._d; OO = m._O; DD = m._D; CC = m._c
A = m._A; K = m._K
out_map = {}
in_map = {}
for (i, j) in A:
    out_map.setdefault(i, []).append((i, j))
    in_map.setdefault(j, []).append((i, j))
DemO = {}
orig_to_ks = {}
for k in K:
    s = OO[k]
    DemO[s] = DemO.get(s, 0.0) + dd[k]
    orig_to_ks.setdefault(s, []).append(k)
DemI = {}
dest_to_ks = {}
for k in K:
    s = OO[k]; t = DD[k]
    if s != t:
        DemI[t] = DemI.get(t, 0.0) + dd[k]
        dest_to_ks.setdefault(t, []).append(k)
eps = 1e-9
for s, Dem in DemO.items():
    if Dem <= eps:
        continue
    outs = out_map.get(s, [])
    if not outs:
        continue
    m.addConstr(gp.quicksum(min(U[e], Dem) * y[e] for e in outs) >= Dem)
for t, Dem in DemI.items():
    if Dem <= eps:
        continue
    inns = in_map.get(t, [])
    if not inns:
        continue
    m.addConstr(gp.quicksum(min(U[e], Dem) * y[e] for e in inns) >= Dem)
for k in K:
    dk = dd[k]
    if dk <= eps:
        continue
    s = OO[k]
    for (i, j) in out_map.get(s, []):
        uij = U[i, j]
        if uij > dk + eps and uij >= 1.5 * dk - 1e-9:
            m.addConstr(x[i, j, k] <= dk * y[i, j])
    t = DD[k]
    if t != s:
        for (i, j) in in_map.get(t, []):
            uij = U[i, j]
            if uij > dk + eps and uij >= 1.5 * dk - 1e-9:
                m.addConstr(x[i, j, k] <= dk * y[i, j])
for s, Dem in DemO.items():
    if Dem <= eps:
        continue
    ks = orig_to_ks.get(s, [])
    if not ks:
        continue
    for e in out_map.get(s, []):
        if U[e] > Dem + eps:
            need = False
            for k in ks:
                if U[e] < 1.5 * dd[k] - 1e-9:
                    need = True
                    break
            if need:
                m.addConstr(gp.quicksum(x[e[0], e[1], k] for k in ks) <= Dem * y[e])
for t, Dem in DemI.items():
    if Dem <= eps:
        continue
    ks = dest_to_ks.get(t, [])
    if not ks:
        continue
    for e in in_map.get(t, []):
        if U[e] > Dem + eps:
            need = False
            for k in ks:
                if U[e] < 1.5 * dd[k] - 1e-9:
                    need = True
                    break
            if need:
                m.addConstr(gp.quicksum(x[e[0], e[1], k] for k in ks) <= Dem * y[e])
totalDem = sum(dd[k] for k in K)
thr = 0.8 * totalDem
Huge = [(i, j) for (i, j) in A if U[i, j] >= thr - 1e-9]
if len(Huge) > 12:
    Huge = sorted(Huge, key=lambda a: CC[a])[:12]
for (i, j) in Huge:
    uij = U[i, j]
    for k in K:
        dk = dd[k]
        if uij <= dk + eps:
            continue
        s = OO[k]
        t = DD[k]
        if s == i and uij >= 1.5 * dk - 1e-9:
            continue
        if t == j and s != t and uij >= 1.5 * dk - 1e-9:
            continue
        m.addConstr(x[i, j, k] <= dk * y[i, j])
