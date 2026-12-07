"""
Library entry tsp_opus_quetzal_20261123_154250_sonnet_agent: claim safe, problem tsp.
Lean proof: tsp_opus_quetzal_20261123_154250_sonnet_agent.lean (same folder). Source: tsp_opus_quetzal_20261123_154250_sonnet_agent.

IDEA: This cut works from the LP side instead of the 1‑tree side. I solve a separate, cheap auxiliary LP: the assignment relaxation plus subtour‑elimination constraints (SECs) found by exact separation. Each round I first take connected components of the support graph. If the support is connected, I run Stoer–Wagner min‑cut on the symmetrised flow w_ij = x_ij + x_ji and keep every phase cut with w(δ(S)) < 2. I repeat until no violated SEC remains, which reaches the SEC (Held–Karp‑strength) LP bound LB. A nearest‑neighbour + 2‑opt tour gives an upper bound UB.

The cut adds three things to the MTZ model:
1. **Arc elimination by LP reduced costs.** By LP duality, any tour using arc (i,j) costs at least LB + rc_ij. Arcs at their upper bound have rc ≤ 0, so they only raise this bound. Every arc with rc_ij > UB − LB is therefore absent from all optimal tours. These arcs are fixed to 0 in a single aggregated row.
2. **The binding SECs from the final LP.** Each is written as "sum of x over arcs inside S ≤ |S| − 1" over the smaller side of the cut. These are valid for every Hamiltonian tour and are exactly the rows that carry the bound. Only binding rows are added, so the model stays light.
3. **Desrochers–Laporte lifted bounds on u.** These are u_i ≤ n − (n−2)·x_1i and u_i ≥ 2 + (n−2)·x_i1. They are valid because the successor of the depot has position 2 and its predecessor has position n.

Unlike heuristic neighbour‑cluster SECs, the separation here is exact and driven by the LP. The model therefore receives the actual cuts that make Gurobi's root bound jump from the weak MTZ value to the Held–Karp value. The reduced‑cost fixing also shrinks the arc set using an independent dual certificate.

Note from a counterexample search: this cut removes a feasible point (instance tiny_tsp_ties_0, row `1 x[1,4] + 1 x[4,1] + 1 x[1,5] + 1 x[5,1] + 1 x[2,3] + 1 x[3,2] + 1 x[3,4] + 1 x[4,3] == 0`), so it is NOT valid. Do not try `cut_valid`: prove `theorem cut_safe : formulation.SafeCut Cut` 
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
N = n
INF = float("inf")
for i in range(2, N + 1):
    if (1, i) in x:
        m.addConstr(u[i] <= N - (N - 2) * x[1, i], name="dl_ub_%d" % i)
    if (i, 1) in x:
        m.addConstr(u[i] >= 2 + (N - 2) * x[i, 1], name="dl_lb_%d" % i)
if N >= 5:
    D = [[0.0] * (N + 1) for _ in range(N + 1)]
    for i in range(1, N + 1):
        for j in range(1, N + 1):
            if i != j:
                D[i][j] = min(c[i, j], c[j, i])
    tour = [1]
    seen = [False] * (N + 1)
    seen[1] = True
    cur = 1
    for _ in range(N - 1):
        bj, bd = -1, INF
        for j in range(2, N + 1):
            if not seen[j] and D[cur][j] < bd:
                bd, bj = D[cur][j], j
        tour.append(bj)
        seen[bj] = True
        cur = bj
    improved = True
    passes = 0
    while improved and passes < 40:
        improved = False
        passes += 1
        for a_ in range(0, N - 2):
            for b_ in range(a_ + 2, N if a_ > 0 else N - 1):
                p, q = tour[a_], tour[a_ + 1]
                r, s = tour[b_], tour[(b_ + 1) % N]
                if D[p][r] + D[q][s] < D[p][q] + D[r][s] - 1e-12:
                    tour[a_ + 1:b_ + 1] = reversed(tour[a_ + 1:b_ + 1])
                    improved = True
    fw = sum(c[tour[k], tour[(k + 1) % N]] for k in range(N))
    bw = sum(c[tour[(k + 1) % N], tour[k]] for k in range(N))
    UB = min(fw, bw)

    aux = gp.Model("sec_aux")
    aux.Params.OutputFlag = 0
    aux.Params.Method = 1
    arcs = list(c.keys())
    y = aux.addVars(arcs, lb=0.0, ub=1.0, name="y")
    aux.setObjective(gp.quicksum(c[a] * y[a] for a in arcs), GRB.MINIMIZE)
    for i in range(1, N + 1):
        aux.addConstr(gp.quicksum(y[i, j] for j in range(1, N + 1) if j != i) == 1)
        aux.addConstr(gp.quicksum(y[j, i] for j in range(1, N + 1) if j != i) == 1)
    secs = {}

    def add_sec(S):
        if len(S) > N - len(S):
            S = frozenset(range(1, N + 1)) - S
        S = frozenset(S)
        if len(S) < 2 or len(S) > N - 2 or S in secs:
            return False
        secs[S] = aux.addConstr(
            gp.quicksum(y[a, b] for a in S for b in S if a != b) <= len(S) - 1)
        return True

    solved = False
    for rnd in range(60):
        aux.optimize()
        if aux.Status != GRB.OPTIMAL:
            break
        solved = True
        yv = aux.getAttr("X", y)
        w = [[0.0] * N for _ in range(N)]
        for (i, j), v in yv.items():
            if v > 1e-9:
                w[i - 1][j - 1] += v
                w[j - 1][i - 1] += v
        # connected components of support
        comp = [-1] * N
        nc = 0
        for s0 in range(N):
            if comp[s0] < 0:
                stack = [s0]
                comp[s0] = nc
                while stack:
                    v = stack.pop()
                    row = w[v]
                    for t in range(N):
                        if comp[t] < 0 and row[t] > 1e-6:
                            comp[t] = nc
                            stack.append(t)
                nc += 1
        found = 0
        if nc > 1:
            for k in range(nc):
                S = frozenset(i + 1 for i in range(N) if comp[i] == k)
                if add_sec(S):
                    found += 1
        else:
            G = [row[:] for row in w]
            nodes = list(range(N))
            members = [[i + 1] for i in range(N)]
            while len(nodes) > 1:
                start = nodes[0]
                key = {v: G[start][v] for v in nodes if v != start}
                prev, last = start, start
                cutv = 0.0
                while key:
                    v = max(key, key=key.get)
                    cutv = key.pop(v)
                    prev, last = last, v
                    Gv = G[v]
                    for t in key:
                        key[t] += Gv[t]
                if cutv < 2.0 - 1e-4:
                    if add_sec(frozenset(members[last])):
                        found += 1
                s_, t_ = prev, last
                Gs, Gt = G[s_], G[t_]
                for v in nodes:
                    if v != s_ and v != t_:
                        Gs[v] += Gt[v]
                        G[v][s_] = Gs[v]
                members[s_] += members[t_]
                nodes.remove(t_)
        if found == 0:
            break
    else:
        aux.optimize()
        solved = aux.Status == GRB.OPTIMAL

    if solved and aux.Status == GRB.OPTIMAL:
        LB = aux.ObjVal
        rc = aux.getAttr("RC", y)
        gap = UB - LB
        tol = 1e-5 * abs(UB) + 1e-6
        elim = [a for a in arcs if rc[a] > gap + tol]
        elimset = set(elim)
        if elim:
            m.addConstr(gp.quicksum(x[a] for a in elim) == 0, name="lp_rc_elim")
        idx = 0
        for S, con in secs.items():
            if con.Slack < 1e-6:
                arcs_in = [(a, b) for a in S for b in S if a != b and (a, b) not in elimset]
                if len(arcs_in) > len(S) - 1:
                    m.addConstr(gp.quicksum(x[a] for a in arcs_in) <= len(S) - 1,
                                name="lp_sec_%d" % idx)
                    idx += 1
    aux.dispose()
