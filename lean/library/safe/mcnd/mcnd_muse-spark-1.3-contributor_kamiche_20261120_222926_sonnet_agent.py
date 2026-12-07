"""
Library entry mcnd_muse-spark-1.3-contributor_kamiche_20261120_222926_sonnet_agent: claim safe, problem mcnd.
Lean proof: mcnd_muse-spark-1.3-contributor_kamiche_20261120_222926_sonnet_agent.lean (same folder). Source: mcnd_muse-spark-1.3-contributor_kamiche_20261120_222926_sonnet_agent.

IDEA: Intersection keeps the common core of both parents — per-commodity strong links x[o,j,k]<=d[k]y[o,j] and x[i,t,k]<=d[k]y[i,t] when u>d[k] — keeps Parent 1's light aggregated origin/destination cardinality/disjunctive covers and keeps Parent 2's Hamiltonian-cycle transit strengthening, while dropping Parent 1's per-k lifted covers and Parent 2's duplicated per-k >=1 covers and top-5 transit arcs. Aggregated: let Dtot be total demand originating at o (terminating at t); let H={u>=Dtot}, S=rest; open capacity must cover Dtot, so if no H then sum y>=need where need is min number of largest-u arcs covering Dtot, if H exists but S alone cannot cover then sum_H y>=1, else sum_S y+need_S sum_H y>=need_S. This is valid for every integer feasible flow. Transit: with c>0 any directed cycle in one commodity can be cancelled to stay feasible and strictly reduce cost, so every optimal integer solution is cycle-free per commodity and satisfies x[i,j,k]<=d[k] when y=1 and 0 when y=0, i.e. x<=d[k]y; the huge-capacity Hamiltonian arcs with u=total demand>>d[k] give LP cheat y=x/u and are forced up by disaggregated x<=d[k]y, skipping arcs already covered as terminal and arcs entering O[k]/leaving D[k] that are zero in any acyclic optimum to keep the model sparse and fast.

Note from a counterexample search: this cut removes a feasible point (instance tiny_mcnd_cycle_1, row `1 x[1,2,1] + -4 y[1,2] <= 0`), so it is NOT valid. Do not try `cut_valid`: prove `theorem cut_safe : formulation.SafeCut Cut` (the cut keeps at least one optimal solution).
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, y = m._x, m._y
O, DD, dd, uu = m._O, m._D, m._d, m._u
A, K = m._A, m._K
out_map = {}
in_map = {}
for (i, j) in A:
    out_map.setdefault(i, []).append(j)
    in_map.setdefault(j, []).append(i)
eps = 1e-9
# Hamiltonian huge-capacity arcs
total = 0.0
for k in K:
    dk = dd[k]
    if dk is not None:
        total += dk
H = [(i, j) for (i, j) in A if uu[i, j] + 1e-6 >= total and total > eps]
if len(H) < 2:
    try:
        maxd = max(dd[k] for k in K)
    except Exception:
        maxd = 0.0
    H = [(i, j) for (i, j) in A if uu[i, j] > 3.0 * maxd + 1e-9]
    if len(H) == 0:
        H = sorted(A, key=lambda a: uu[a], reverse=True)[:len(m._N)]
# aggregated totals per distinct origin / destination
orig_dem = {}
dest_dem = {}
for k in K:
    dk = dd[k]
    if dk is None or dk <= eps:
        continue
    o = O[k]
    t = DD[k]
    if o == t:
        continue
    orig_dem[o] = orig_dem.get(o, 0.0) + dk
    dest_dem[t] = dest_dem.get(t, 0.0) + dk
for o, Dtot in orig_dem.items():
    outs = out_map.get(o, [])
    if not outs:
        continue
    huge = [j for j in outs if uu[o, j] + eps >= Dtot]
    small = [j for j in outs if uu[o, j] + eps < Dtot]
    if not huge:
        caps = sorted((uu[o, j] for j in outs), reverse=True)
        acc = 0.0
        need = len(outs)
        for idx, cap in enumerate(caps):
            acc += cap
            if acc + eps >= Dtot:
                need = idx + 1
                break
        m.addConstr(gp.quicksum(y[o, j] for j in outs) >= need, name=f"c_agg_out[{o}]")
    else:
        tot_small = sum(uu[o, j] for j in small)
        if tot_small + eps < Dtot:
            m.addConstr(gp.quicksum(y[o, j] for j in huge) >= 1, name=f"c_force_out[{o}]")
        elif small:
            caps = sorted((uu[o, j] for j in small), reverse=True)
            acc = 0.0
            need_small = len(small)
            for idx, cap in enumerate(caps):
                acc += cap
                if acc + eps >= Dtot:
                    need_small = idx + 1
                    break
            m.addConstr(gp.quicksum(y[o, j] for j in small) + need_small * gp.quicksum(y[o, j] for j in huge) >= need_small, name=f"c_disj_out[{o}]")
        else:
            m.addConstr(gp.quicksum(y[o, j] for j in huge) >= 1, name=f"c_force_out[{o}]")
for t, Dtot in dest_dem.items():
    ins = in_map.get(t, [])
    if not ins:
        continue
    huge = [i for i in ins if uu[i, t] + eps >= Dtot]
    small = [i for i in ins if uu[i, t] + eps < Dtot]
    if not huge:
        caps = sorted((uu[i, t] for i in ins), reverse=True)
        acc = 0.0
        need = len(ins)
        for idx, cap in enumerate(caps):
            acc += cap
            if acc + eps >= Dtot:
                need = idx + 1
                break
        m.addConstr(gp.quicksum(y[i, t] for i in ins) >= need, name=f"c_agg_in[{t}]")
    else:
        tot_small = sum(uu[i, t] for i in small)
        if tot_small + eps < Dtot:
            m.addConstr(gp.quicksum(y[i, t] for i in huge) >= 1, name=f"c_force_in[{t}]")
        elif small:
            caps = sorted((uu[i, t] for i in small), reverse=True)
            acc = 0.0
            need_small = len(small)
            for idx, cap in enumerate(caps):
                acc += cap
                if acc + eps >= Dtot:
                    need_small = idx + 1
                    break
            m.addConstr(gp.quicksum(y[i, t] for i in small) + need_small * gp.quicksum(y[i, t] for i in huge) >= need_small, name=f"c_disj_in[{t}]")
        else:
            m.addConstr(gp.quicksum(y[i, t] for i in huge) >= 1, name=f"c_force_in[{t}]")
for k in K:
    dk = dd[k]
    if dk is None or dk <= eps:
        continue
    o = O[k]
    t = DD[k]
    if o == t:
        continue
    for j in out_map.get(o, []):
        if uu[o, j] > dk + eps:
            m.addConstr(x[o, j, k] <= dk * y[o, j], name=f"c_sOut[{k},{j}]")
    for i in in_map.get(t, []):
        if uu[i, t] > dk + eps:
            m.addConstr(x[i, t, k] <= dk * y[i, t], name=f"c_sIn[{k},{i}]")
    for (i, j) in H:
        if i == o or j == t:
            continue
        if j == o or i == t:
            continue
        if uu[i, j] <= dk + eps:
            continue
        m.addConstr(x[i, j, k] <= dk * y[i, j], name=f"c_sH[{k},{i},{j}]")
