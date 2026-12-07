"""
Library entry tsp_muse-spark-1.3-contributor_harpie_20261122_152711_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_muse-spark-1.3-contributor_harpie_20261122_152711_sonnet_agent.lean (same folder). Source: tsp_muse-spark-1.3-contributor_harpie_20261122_152711_sonnet_agent.

IDEA: Hybrid keeps Parent 1's light backbone as structure: single-commodity Gavish-Graves flow of n-1 units out of depot 1 with unit demand elsewhere usable only where x=1 capped by (n-1)x[1,j] and (n-2)x[i,j] feasible by putting n-k flow on the k-th tour arc and 0 on return, plus O(n) geometry-guided DFJ pair/triple cuts and depot u-links, and injects Parent 2's numerical/conditional features: permutation sum u=n(n+1)/2, tight successor upper bound u[i]+(n-2)x[1,i]<=n complementary to u[i]+x[1,i]>=3 and predecessor u[i]-(n-2)x[i,1]>=2, lifted consecutive bound u[j]-u[i]+(n-3)x[i,j]+(n-1)x[j,i]<=n-2 which is tight at n-2 when x[i,j]=1 with gap 1, when x[j,i]=1 with gap -1, else bounded by n-2, and larger k=3 neighbourhood sets. All are valid on every tour, cut MTZ fractional subtours, collapsed-u and cheap local 2/3/4-cycles, but the consecutive bound is sparsified to nearest-neighbour pairs only and DFJ to 3/4-sets so LP overhead stays O(n) beyond the flow.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
n = m._n
arcs_f = [(i, j) for i in range(1, n + 1) for j in range(2, n + 1) if i != j]
f = m.addVars(arcs_f, lb=0.0, ub=n - 1, vtype=GRB.CONTINUOUS, name="hyf")
m.addConstr(gp.quicksum(f[1, j] for j in range(2, n + 1)) == n - 1, name="hy_depot")
m.addConstrs((gp.quicksum(f[j, i] for j in range(1, n + 1) if j != i) - gp.quicksum(f[i, j] for j in range(2, n + 1) if j != i) == 1 for i in range(2, n + 1)), name="hy_cons")
m.addConstrs((f[1, j] <= (n - 1) * x[1, j] for j in range(2, n + 1)), name="hy_cap1")
if n > 2:
    m.addConstrs((f[i, j] <= (n - 2) * x[i, j] for i in range(2, n + 1) for j in range(2, n + 1) if i != j), name="hy_cap2")
m.addConstr(gp.quicksum(u[i] for i in range(1, n + 1)) == n * (n + 1) // 2, name="hy_permsum")
m.addConstrs((u[i] + x[1, i] >= 3 for i in range(2, n + 1)), name="hy_first")
m.addConstrs((u[i] + (n - 2) * x[1, i] <= n for i in range(2, n + 1)), name="hy_succ")
m.addConstrs((u[i] - (n - 2) * x[i, 1] >= 2 for i in range(2, n + 1)), name="hy_pred")
done = set()
if n > 2:
    for i in range(2, n + 1):
        m.addConstr(x[1, i] + x[i, 1] <= 1, name="hy_depotpair_%d" % i)
        done.add((1, i) if 1 < i else (i, 1))
    for i in range(1, n + 1):
        j = min((k for k in range(1, n + 1) if k != i), key=lambda k: c[i, k])
        a, b = (i, j) if i < j else (j, i)
        if (a, b) not in done:
            done.add((a, b))
            m.addConstr(x[a, b] + x[b, a] <= 1, name="hy_pair_%d_%d" % (a, b))
if n > 2 and n > 3:
    for (a, b) in list(done):
        if a >= 2 and b >= 2:
            m.addConstr(u[b] - u[a] + (n - 3) * x[a, b] + (n - 1) * x[b, a] <= n - 2, name="hy_consec_%d_%d" % (a, b))
            m.addConstr(u[a] - u[b] + (n - 3) * x[b, a] + (n - 1) * x[a, b] <= n - 2, name="hy_consec_%d_%d" % (b, a))
if n > 3:
    seen = set()
    for i in range(1, n + 1):
        ordered = sorted((j for j in range(1, n + 1) if j != i), key=lambda j: c[i, j])
        for k in (2, 3):
            S = tuple(sorted([i] + ordered[:k]))
            if len(S) > 2 and len(S) < n:
                seen.add(S)
    for S in seen:
        m.addConstr(gp.quicksum(x[a, b] for a in S for b in S if a != b) <= len(S) - 1, name="hy_dfj_%s" % ("_".join(map(str, S)),))
