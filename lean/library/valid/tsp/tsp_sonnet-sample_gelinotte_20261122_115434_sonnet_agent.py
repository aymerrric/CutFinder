"""
Library entry tsp_sonnet-sample_gelinotte_20261122_115434_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_sonnet-sample_gelinotte_20261122_115434_sonnet_agent.lean (same folder). Source: tsp_sonnet-sample_gelinotte_20261122_115434_sonnet_agent.

IDEA: Lift the bounds on the position variables u using the depot arcs, and add the 2-cycle cuts. Take an optimal tour with u set to the true positions. If x[1,i]=1, city i is second and u[i]=2. Otherwise u[i]≥3, so u[i] ≥ 3 − x[1,i]. If x[i,1]=1, city i is last and u[i]=n. Otherwise u[i]≤n−1, so u[i] ≤ n−1 + x[i,1]. Both bounds hold for every optimal tour when n≥3. The base model only has 2≤u≤n, so its LP relaxation lets fractional x tie the depot arcs to u very loosely. These cuts link them, which tightens the big-M MTZ relaxation. The 2-cycle cuts x[i,j]+x[j,i]≤1 hold in any tour with n≥3, and they remove the many fractional 2-cycles that the weak MTZ rows allow. The family has only about 2n + n²/2 rows, so the model stays light.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, u, n = m._x, m._u, m._n
m.addConstrs((u[i] >= 3 - x[1, i] for i in range(2, n + 1)), name="lb_lift")
m.addConstrs((u[i] <= n - 1 + x[i, 1] for i in range(2, n + 1)), name="ub_lift")
m.addConstrs(
    (x[i, j] + x[j, i] <= 1 for i in range(1, n + 1) for j in range(i + 1, n + 1)),
    name="two_cycle",
)
