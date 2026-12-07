"""
Library entry cwlp_muse-spark-1.3-contributor_murene_20261111_110513_sonnet_agent: claim valid, problem cwlp.
Lean proof: cwlp_muse-spark-1.3-contributor_murene_20261111_110513_sonnet_agent.lean (same folder). Source: cwlp_muse-spark-1.3-contributor_murene_20261111_110513_sonnet_agent.

IDEA: Intersection keeps Parent-1's proven core — infeasible-arc fixing, aggregated knapsack u*y>=D, sorted-capacity prefix bound L lifted by global-large count Q and greedy-cardinality bound Lcard, per-warehouse large clique d>u[j]/2 sum<=y and smallest-first Kmax[j] cardinality sum<=K*y, and sparse cheapest-arc linking lifted to maximal want-internal cliques — and adds Parent-2's complementary free strength: per-warehouse medium tier d>u[j]/3 sum<=2*y since any three exceed u[j], tier open bounds ceil(|T3|/2) and ceil(|T4|/3) maximized into the same single open row, and a third cheapest arc only for global larges d>umax/2. All are valid by capacity: y=0 forces x=0, larges are pairwise incompatible, mediums are 3-wise incompatible, Kmax is optimal for cardinality so open j holds at most Kmax[j], and C(i,j)={i} plus incompatible want-larges is pairwise incompatible so sum<=y dominates pairs. It stays O(|I|+|J|) sparse rows with dominance/dedup, cutting fractional overpacking and lifting y on cheap arcs for a stronger LP bound.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, y = m._x, m._y
for (ii, jj), vv in x.items():
    if d[ii] > u[jj]:
        vv.ub = 0
Dtot = sum(d[i] for i in I)
us = sorted((u[j] for j in J), reverse=True)
Lpref = 0
s = 0
for v in us:
    if s >= Dtot:
        break
    s += v
    Lpref += 1
total = s
umax = us[0] if us else 0
pos = [i for i in I if d[i] > 0]
order_desc = sorted(pos, key=lambda ii: d[ii], reverse=True)
order_asc = sorted(pos, key=lambda ii: d[ii])
feas_by_j = {}
Kmax_by_j = {}
large_sets = {}
card_added = {}
for j in J:
    uj = u[j]
    if uj <= 0:
        continue
    lst = [ii for ii in order_asc if d[ii] <= uj and (ii, j) in x]
    if not lst:
        Kmax_by_j[j] = 0
        continue
    feas_by_j[j] = lst
    cum = 0
    K = 0
    for ii in lst:
        if cum + d[ii] <= uj:
            cum += d[ii]
            K += 1
        else:
            break
    Kmax_by_j[j] = K
    if K == 1:
        m.addConstr(gp.quicksum(x[i, j] for i in lst) <= y[j], name=f"card1_{j}")
        card_added[j] = 1
        continue
    Lset = [i for i in lst if d[i] * 2 > uj]
    if len(Lset) >= 2:
        m.addConstr(gp.quicksum(x[i, j] for i in Lset) <= y[j], name=f"large_{j}")
        large_sets[j] = set(Lset)
    if K > 2:
        Mset = [i for i in lst if d[i] * 3 > uj]
        if len(Mset) >= 3:
            m.addConstr(gp.quicksum(x[i, j] for i in Mset) <= 2 * y[j], name=f"med_{j}")
    if K >= 1 and K < len(lst):
        m.addConstr(gp.quicksum(x[i, j] for i in lst) <= K * y[j], name=f"card_{j}")
        card_added[j] = K
if Dtot > 0:
    m.addConstr(gp.quicksum(u[j] * y[j] for j in J) >= Dtot, name="cap_knap")
    Q = 0
    for i in pos:
        di = d[i]
        if di <= umax and di * 2 > umax:
            Q += 1
    Kvals = sorted(Kmax_by_j.values(), reverse=True)
    acc = 0
    Lcard = 0
    for v in Kvals:
        if acc >= len(pos):
            break
        acc += v
        Lcard += 1
    if acc < len(pos):
        Lcard = 0
    T3 = [i for i in pos if d[i] <= umax and d[i] * 3 > umax] if umax > 0 else []
    T4 = [i for i in pos if d[i] <= umax and d[i] * 4 > umax] if umax > 0 else []
    Lt3 = (len(T3) + 1) // 2 if T3 else 0
    Lt4 = (len(T4) + 2) // 3 if T4 else 0
    Lf = Lpref
    if Q > Lf:
        Lf = Q
    if Lcard > Lf:
        Lf = Lcard
    if Lt3 > Lf:
        Lf = Lt3
    if Lt4 > Lf:
        Lf = Lt4
    if Lf > 0 and total >= Dtot:
        m.addConstr(gp.quicksum(y[j] for j in J) >= Lf, name="open_lift")
cheap2 = {}
want = {j: [] for j in J}
for i in pos:
    di = d[i]
    bl = []
    for j in J:
        if (i, j) not in x:
            continue
        if u[j] < di:
            continue
        bl.append((c[i, j], j))
    if not bl:
        continue
    bl.sort()
    ncheap = 3 if (umax > 0 and di * 2 > umax) else 2
    top = [jj for _, jj in bl[:ncheap]]
    cheap2[i] = top
    for jj in top:
        want[jj].append(i)
for j in J:
    if want[j]:
        want[j].sort(key=lambda ii: d[ii], reverse=True)
want_large = {}
for j in J:
    wl = want.get(j, [])
    if wl:
        uj = u[j]
        want_large[j] = [k for k in wl if d[k] * 2 > uj]
    else:
        want_large[j] = []
seen = set()
for i in order_desc:
    tops = cheap2.get(i)
    if not tops:
        continue
    di = d[i]
    for j in tops:
        if card_added.get(j) == 1:
            continue
        uj = u[j]
        wl_large = want_large.get(j, [])
        C = [i]
        for k in wl_large:
            if k == i:
                continue
            if d[k] + di > uj:
                C.append(k)
        if len(C) >= 2:
            Lj = large_sets.get(j)
            if Lj is not None and all(v in Lj for v in C):
                continue
            key = (j, frozenset(C))
            if key not in seen:
                seen.add(key)
                m.addConstr(gp.quicksum(x[v, j] for v in C) <= y[j], name=f"clique_{j}_{i}")
            continue
        Lj = large_sets.get(j)
        if Lj is not None and i in Lj:
            continue
        wl = want.get(j, [])
        pk = None
        for k in wl:
            if k == i:
                continue
            if d[k] + di <= uj:
                break
            pk = k
            break
        if pk is None:
            m.addConstr(x[i, j] <= y[j], name=f"cheap_{i}_{j}")
        else:
            key = (j, frozenset((i, pk)))
            if key not in seen:
                seen.add(key)
                a, b = (i, pk) if i < pk else (pk, i)
                m.addConstr(x[i, j] + x[pk, j] <= y[j], name=f"cover_{j}_{a}_{b}")
