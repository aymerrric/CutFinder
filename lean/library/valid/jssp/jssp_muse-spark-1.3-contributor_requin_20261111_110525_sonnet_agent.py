"""
Library entry jssp_muse-spark-1.3-contributor_requin_20261111_110525_sonnet_agent: claim valid, problem jssp.
Lean proof: jssp_muse-spark-1.3-contributor_requin_20261111_110525_sonnet_agent.lean (same folder). Source: jssp_muse-spark-1.3-contributor_requin_20261111_110525_sonnet_agent.

IDEA: Keep Parent-1's light skeleton — one Jackson bottleneck per machine, one successor-clique S[v]+p[v]+sum-after+tmin<=Cmax and one predecessor S[v]>=hmin+sum-before per operation, one predecessor-star chain per machine, and one-y conditional pair rows — but replace its risky min-head+load+min-tail bottleneck by Parent-2's distinct first/last bound min_{f!=l}head[f]+load+tail[l] with second-minimum correction, singleton/suffix/rectangle/complement/triple evaluation and cross-pair high/low, keep Parent-2's valid unique-min tstar/hstar lifts on both cliques and the star chain, keep Parent-2's stronger per-v best opponents max_{u!=v}p[u]+tail[u] and max_{u!=v}head[u]+p[u] with minimal big-Ms M=best_q-tail[v], M2=best_H-head[v] instead of a single star, and keep the cheap SPT sumS plus cross-pair row while fixing Parent-2's risky sumC to the valid n*Cmax>=sumS+load+n*t0. All rows are valid because S[v]>=head[v], Cmax>=S[v]+p[v]+tail[v], same-machine ops are disjoint, first f/last l satisfy S[l]>=S[f]+load-p[l], SPT minimizes common-release sum, and the conditional linearizations are tight when v is before its opponent and relaxed by exactly M/M2 otherwise, raising the LP lower bound with O(N^2) rows.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
S, Cmax, y, p = m._S, m._Cmax, m._y, m._p
head = {}
tail = {}
for j in range(n_jobs):
    run = 0
    for k in range(n_machines):
        head[j, k] = run
        run += p[j, k]
    run = 0
    for k in range(n_machines - 1, -1, -1):
        tail[j, k] = run
        run += p[j, k]
machine_ops = [[] for _ in range(n_machines)]
for j in range(n_jobs):
    for k in range(n_machines):
        machine_ops[machines[j][k]].append((j, k))
h0_of = {}
hstar_of = {}
Ch_of = {}
t0_of = {}
tstar_of = {}
Ct_of = {}
for mm in range(n_machines):
    ops = machine_ops[mm]
    if not ops:
        continue
    h0 = min(head[o] for o in ops)
    hstar = min((head[o] for o in ops if head[o] > h0), default=h0)
    t0 = min(tail[o] for o in ops)
    tstar = min((tail[o] for o in ops if tail[o] > t0), default=t0)
    h0_of[mm] = h0
    hstar_of[mm] = hstar
    Ch_of[mm] = [o for o in ops if head[o] == h0]
    t0_of[mm] = t0
    tstar_of[mm] = tstar
    Ct_of[mm] = [o for o in ops if tail[o] == t0]
def _dbound(Q):
    if not Q:
        return 0
    if len(Q) == 1:
        o = Q[0]
        return head[o] + p[o] + tail[o]
    mh = None
    mh2 = None
    ah = None
    mt = None
    mt2 = None
    at = None
    ld = 0
    for o in Q:
        ld += p[o]
        h = head[o]
        t = tail[o]
        if mh is None or h < mh:
            mh2 = mh
            mh = h
            ah = o
        elif mh2 is None or h < mh2:
            mh2 = h
        if mt is None or t < mt:
            mt2 = mt
            mt = t
            at = o
        elif mt2 is None or t < mt2:
            mt2 = t
    if ah != at:
        return mh + ld + mt
    return ld + min(mh + mt2, mh2 + mt)
for mm in range(n_machines):
    ops = machine_ops[mm]
    if not ops:
        continue
    h0 = h0_of[mm]
    t0 = t0_of[mm]
    best = 0
    for o in ops:
        b = head[o] + p[o] + tail[o]
        if b > best:
            best = b
    oh = sorted(ops, key=lambda o: head[o])
    nn = len(oh)
    for i in range(nn):
        b = _dbound(oh[i:])
        if b > best:
            best = b
    ot = sorted(ops, key=lambda o: tail[o])
    for i in range(nn):
        b = _dbound(ot[i:])
        if b > best:
            best = b
    h_vals = [-1] + list({head[o] for o in ops})
    t_vals = [-1] + list({tail[o] for o in ops})
    for hthr in h_vals:
        for tthr in t_vals:
            Q = [o for o in ops if head[o] >= hthr and tail[o] >= tthr]
            if not Q:
                continue
            b = _dbound(Q)
            if b > best:
                best = b
    for v in ops:
        Q = [o for o in ops if o != v]
        if Q:
            b = _dbound(Q)
            if b > best:
                best = b
    no = len(ops)
    if no >= 3:
        for ii in range(no):
            a = ops[ii]
            for jj in range(ii + 1, no):
                bop = ops[jj]
                for kk in range(jj + 1, no):
                    c = ops[kk]
                    bl = _dbound([a, bop, c])
                    if bl > best:
                        best = bl
    best_low = -1
    best_high = -1
    best_fh = None
    best_lh = None
    for ii in range(no):
        a = ops[ii]
        for jj in range(ii + 1, no):
            bop = ops[jj]
            Hab = head[a] + p[a] + p[bop] + tail[bop]
            Hba = head[bop] + p[a] + p[bop] + tail[a]
            low = Hab if Hab < Hba else Hba
            high = Hba if Hab < Hba else Hab
            if low > best:
                best = low
            if low > best_low:
                best_low = low
                best_high = high
                if high == Hab:
                    best_fh = a
                    best_lh = bop
                else:
                    best_fh = bop
                    best_lh = a
    if best > 0:
        m.addConstr(Cmax >= best, name=f"machine_bottleneck[{mm}]")
    if best_fh is not None and best_high > best_low:
        Mxb = best_high - best_low
        fh = best_fh
        lh = best_lh
        if fh < lh:
            bhl = y[fh[0], fh[1], lh[0], lh[1]]
        else:
            bhl = 1 - y[lh[0], lh[1], fh[0], fh[1]]
        m.addConstr(Cmax + Mxb * (1 - bhl) >= best_high, name=f"cross_pair[{mm}]")
    n = len(ops)
    psorted = sorted(p[o] for o in ops)
    A = sum((n - 1 - i) * psorted[i] for i in range(n))
    loadtot = sum(psorted)
    sumS = gp.quicksum(S[o[0], o[1]] for o in ops)
    m.addConstr(sumS >= n * h0 + A, name=f"sumS[{mm}]")
    m.addConstr(n * Cmax >= sumS + loadtot + n * t0, name=f"sumC[{mm}]")
for j in range(n_jobs):
    for k in range(n_machines):
        mm = machines[j][k]
        t0 = t0_of[mm]
        Ct = Ct_of[mm]
        tstar = tstar_of[mm]
        h0 = h0_of[mm]
        Ch = Ch_of[mm]
        hstar = hstar_of[mm]
        succ_terms = []
        pred_terms = []
        for (jj, kk) in machine_ops[mm]:
            if jj == j and kk == k:
                continue
            pp = p[jj, kk]
            if (jj, kk) < (j, k):
                pred_terms.append(pp * y[jj, kk, j, k])
                succ_terms.append(pp * (1 - y[jj, kk, j, k]))
            else:
                pred_terms.append(pp * (1 - y[j, k, jj, kk]))
                succ_terms.append(pp * y[j, k, jj, kk])
        base = S[j, k] + p[j, k] + gp.quicksum(succ_terms) + t0
        if tail[j, k] == t0 or tstar <= t0 or len(Ct) != 1:
            m.addConstr(base <= Cmax, name=f"succ_clique_lift[{j},{k}]")
        else:
            ot0 = Ct[0]
            if ot0 < (j, k):
                b0 = y[ot0[0], ot0[1], j, k]
            else:
                b0 = 1 - y[j, k, ot0[0], ot0[1]]
            m.addConstr(base + (tstar - t0) * b0 <= Cmax, name=f"succ_clique_lift[{j},{k}]")
        if head[j, k] == h0 or hstar <= h0 or len(Ch) != 1:
            m.addConstr(S[j, k] >= h0 + gp.quicksum(pred_terms), name=f"pred_S_lift[{j},{k}]")
        else:
            oh0 = Ch[0]
            if oh0 < (j, k):
                aaf = 1 - y[oh0[0], oh0[1], j, k]
            else:
                aaf = y[j, k, oh0[0], oh0[1]]
            m.addConstr(S[j, k] >= h0 + gp.quicksum(pred_terms) + (hstar - h0) * aaf, name=f"pred_S_lift[{j},{k}]")
for mm in range(n_machines):
    ops = machine_ops[mm]
    if len(ops) < 2:
        continue
    h0 = h0_of[mm]
    hstar = hstar_of[mm]
    Ch = Ch_of[mm]
    starT = max(ops, key=lambda o: (p[o] + tail[o], tail[o], p[o]))
    pred_terms = []
    for o in ops:
        if o == starT:
            continue
        if o < starT:
            pred_terms.append(p[o] * y[o[0], o[1], starT[0], starT[1]])
        else:
            pred_terms.append(p[o] * (1 - y[starT[0], starT[1], o[0], o[1]]))
    base2 = h0 + gp.quicksum(pred_terms) + p[starT] + tail[starT]
    if head[starT] == h0 or hstar <= h0 or len(Ch) != 1:
        m.addConstr(base2 <= Cmax, name=f"pred_to_Cmax[{mm}]")
    else:
        oh0 = Ch[0]
        if oh0 == starT:
            m.addConstr(base2 <= Cmax, name=f"pred_to_Cmax[{mm}]")
        else:
            if oh0 < starT:
                a0 = 1 - y[oh0[0], oh0[1], starT[0], starT[1]]
            else:
                a0 = y[starT[0], starT[1], oh0[0], oh0[1]]
            m.addConstr(base2 + (hstar - h0) * a0 <= Cmax, name=f"pred_to_Cmax[{mm}]")
    for v in ops:
        best_u = None
        best_q = None
        for u in ops:
            if u == v:
                continue
            q = p[u] + tail[u]
            if best_q is None or q > best_q or (q == best_q and tail[u] > tail[best_u]):
                best_q = q
                best_u = u
        if best_u is not None and best_q is not None and best_q > tail[v]:
            M = best_q - tail[v]
            Sv = S[v[0], v[1]]
            rhs_extra = p[v] + best_q
            if v < best_u:
                m.addConstr(Cmax + M * (1 - y[v[0], v[1], best_u[0], best_u[1]]) >= Sv + rhs_extra, name=f"tail_pair_lift[{v[0]},{v[1]},{mm}]")
            else:
                m.addConstr(Cmax + M * y[best_u[0], best_u[1], v[0], v[1]] >= Sv + rhs_extra, name=f"tail_pair_lift[{v[0]},{v[1]},{mm}]")
    for v in ops:
        best_h = None
        best_H = None
        for u in ops:
            if u == v:
                continue
            H = head[u] + p[u]
            if best_H is None or H > best_H:
                best_H = H
                best_h = u
        if best_h is not None and best_H is not None:
            M2 = best_H - head[v]
            if M2 > 0:
                Sv2 = S[v[0], v[1]]
                if best_h < v:
                    m.addConstr(Sv2 + M2 * (1 - y[best_h[0], best_h[1], v[0], v[1]]) >= best_H, name=f"head_pair_lift[{v[0]},{v[1]},{mm}]")
                else:
                    m.addConstr(Sv2 + M2 * y[v[0], v[1], best_h[0], best_h[1]] >= best_H, name=f"head_pair_lift[{v[0]},{v[1]},{mm}]")
