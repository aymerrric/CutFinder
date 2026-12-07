"""
Library entry tsp_sonnet-sample_albatros_20261122_175851_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_sonnet-sample_albatros_20261122_175851_sonnet_agent.lean (same folder). Source: tsp_sonnet-sample_albatros_20261122_175851_sonnet_agent.

IDEA: This cut combines two families that were not in the rejected answer. The first tightens the position variables u[j] using the depot arcs. In any tour u[j]=2 if x[1,j]=1, u[j]=n if x[j,1]=1, and 3≤u[j]≤n-1 otherwise (for n≥3 the two depot arcs cannot both be 1). So 3 - x[1,j] + (n-3)·x[j,1] ≤ u[j] ≤ n-1 + x[j,1] - (n-3)·x[1,j] holds exactly in every case. This only needs 2(n-1) rows and strengthens the weak MTZ big-M relaxation by linking u to the depot arcs. The second family eliminates 2-cycles with x[i,j]+x[j,i] ≤ 1 for i<j. It is valid for n≥3 because an arc pair i→j→i would close a subtour, and the MTZ relaxation permits it fractionally, so these rows cut off many fractional points at roughly n²/2 cost.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, u, n = m._x, m._u, m._n
if n >= 4:
    m.addConstrs(
        (u[j] >= 3 - x[1, j] + (n - 3) * x[j, 1] for j in range(2, n + 1)),
        name="dl_lb",
    )
    m.addConstrs(
        (u[j] <= n - 1 + x[j, 1] - (n - 3) * x[1, j] for j in range(2, n + 1)),
        name="dl_ub",
    )
    m.addConstrs(
        (x[i, j] + x[j, i] <= 1 for i in range(1, n + 1) for j in range(i + 1, n + 1)),
        name="no2cycle",
    )
