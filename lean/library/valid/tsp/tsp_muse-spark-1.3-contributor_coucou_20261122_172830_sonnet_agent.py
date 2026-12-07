"""
Library entry tsp_muse-spark-1.3-contributor_coucou_20261122_172830_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_muse-spark-1.3-contributor_coucou_20261122_172830_sonnet_agent.lean (same folder). Source: tsp_muse-spark-1.3-contributor_coucou_20261122_172830_sonnet_agent.

IDEA: Crossover keeping the least-risky strengths of both parents in one light skeleton: consensus depot anchoring with Parent 1's tighter predecessor/successor fixing and O(n) depot 2-cycles, Parent 1's single-commodity flow with supply n-1, flow conservation, exact depot equality f[1,j]=(n-1)x[1,j] and tight n-2 cap as the bound engine plus sparse f>=x, Parent 1's sparse Desrochers-Laporte lift on a shared K-nearest neighbourhood complemented by Parent 2's sparse upper-MTZ equality forcing u[j]=u[i]+1 on used internal arcs, and a unified sparse DFJ family with Parent 1's mutual-neighbourhood filtered triples plus Parent 2's per-center 4-sets. Any tour satisfies all with canonical u and flow n-k on its k-th arc, so all cuts are valid; dense Parent 2 2-cycles and redundant per-city min-cost floors implied by degree constraints are dropped and K is shared to keep only O(n^2) flow rows plus O(nK) sparse rows.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
n = m._n
m.addConstrs((u[j] + x[1, j] - (n - 3) * x[j, 1] >= 3 for j in range(2, n + 1)), name="x_posLB")
m.addConstrs((u[j] + (n - 3) * x[1, j] - x[j, 1] <= n - 1 for j in range(2, n + 1)), name="x_posUB")
m.addConstrs((x[1, j] + x[j, 1] <= 1 for j in range(2, n + 1)), name="x_d2")
K = 6
if K > n - 1:
    K = n - 1
Kt = 4
if Kt > K:
    Kt = K
neigh = {}
for i in range(1, n + 1):
    neigh[i] = sorted((j for j in range(1, n + 1) if j != i), key=lambda j, i=i: c[i, j])[:K]
neigh_set = {i: set(neigh[i]) for i in neigh}
m.addConstrs((u[i] - u[j] + (n - 1) * x[i, j] + (n - 3) * x[j, i] <= n - 2 for i in range(2, n + 1) for j in neigh[i] if j >= 2 and j != i), name="x_DL")
m.addConstrs((u[j] - u[i] + (n - 3) * x[i, j] <= n - 2 for i in range(2, n + 1) for j in neigh[i] if j >= 2 and j != i), name="x_UP")
f = m.addVars([(i, j) for (i, j) in x.keys() if j != 1], lb=0.0, ub=n - 1, vtype=GRB.CONTINUOUS, name="x_flow")
for i in range(2, n + 1):
    for j in range(2, n + 1):
        if i != j:
            f[i, j].UB = float(n - 2)
m.addConstr(gp.quicksum(f[1, j] for j in range(2, n + 1)) == n - 1, name="x_supply")
m.addConstrs((gp.quicksum(f[i, k] for i in range(1, n + 1) if i != k) - gp.quicksum(f[k, j] for j in range(2, n + 1) if j != k) == 1 for k in range(2, n + 1)), name="x_cons")
m.addConstrs((f[1, j] == (n - 1) * x[1, j] for j in range(2, n + 1)), name="x_depotEq")
m.addConstrs((f[i, j] <= (n - 2) * x[i, j] for i in range(2, n + 1) for j in range(2, n + 1) if i != j), name="x_flowUp")
m.addConstrs((f[i, j] >= x[i, j] for i in range(2, n + 1) for j in neigh[i] if j != 1 and j != i), name="x_lowS")
seen2 = set()
pairs = []
for i in range(2, n + 1):
    for j in neigh[i]:
        if j < 2 or j == i:
            continue
        a, b = (i, j) if i < j else (j, i)
        if (a, b) not in seen2:
            seen2.add((a, b))
            pairs.append((a, b))
if pairs:
    m.addConstrs((x[a, b] + x[b, a] <= 1 for (a, b) in pairs), name="x_c2")
if n > 3:
    seen3 = set()
    trips = []
    for i in range(1, n + 1):
        nb = neigh[i][:Kt]
        L = len(nb)
        for a in range(L):
            for b in range(a + 1, L):
                aa = nb[a]
                bb = nb[b]
                if not (bb in neigh_set[aa] or aa in neigh_set[bb]):
                    continue
                S = tuple(sorted((i, aa, bb)))
                if S not in seen3:
                    seen3.add(S)
                    trips.append(S)
    if trips:
        m.addConstrs((x[s0, s1] + x[s1, s0] + x[s0, s2] + x[s2, s0] + x[s1, s2] + x[s2, s1] <= 2 for (s0, s1, s2) in trips), name="x_c3")
if n > 4:
    seen4 = set()
    quads = []
    for i in range(1, n + 1):
        nb = neigh[i][:3]
        if len(nb) < 3:
            continue
        S = tuple(sorted((i,) + tuple(nb)))
        if len(S) != 4:
            continue
        if S not in seen4:
            seen4.add(S)
            quads.append(S)
    if quads:
        m.addConstrs((gp.quicksum(x[a, b] for a in S for b in S if a != b) <= 3 for S in quads), name="x_c4")
m.update()
