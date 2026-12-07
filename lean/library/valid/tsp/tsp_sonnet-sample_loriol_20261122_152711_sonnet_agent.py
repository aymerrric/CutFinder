"""
Library entry tsp_sonnet-sample_loriol_20261122_152711_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_sonnet-sample_loriol_20261122_152711_sonnet_agent.lean (same folder). Source: tsp_sonnet-sample_loriol_20261122_152711_sonnet_agent.

IDEA: Add two light families of valid inequalities. (1) 2-cycle elimination: x[i,j] + x[j,i] <= 1 for every pair i<j, valid for n >= 3 because a tour on three or more cities never uses both directions of an edge. The big-M MTZ rows let the LP relaxation put 1/2 on both arcs of a pair, and these rows cut that off. (2) Depot-linked position bounds: u[i] >= 2 + (n-2)·x[i,1], because the city that returns to the depot is last and has u = n, and u[j] <= n - (n-2)·x[1,j], because the city after the depot has u = 2. When the arc is unused each bound reduces to the existing variable bounds, so no tour is removed. Together they add about n²/2 + 2n rows and tighten the weak MTZ relaxation at both ends of the tour.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, u, n = m._x, m._u, m._n
if n >= 3:
    m.addConstrs(
        (x[i, j] + x[j, i] <= 1
         for i in range(1, n + 1) for j in range(i + 1, n + 1)),
        name="no2cycle",
    )
    m.addConstrs(
        (u[i] >= 2 + (n - 2) * x[i, 1] for i in range(2, n + 1)),
        name="last_pos",
    )
    m.addConstrs(
        (u[j] <= n - (n - 2) * x[1, j] for j in range(2, n + 1)),
        name="first_pos",
    )
