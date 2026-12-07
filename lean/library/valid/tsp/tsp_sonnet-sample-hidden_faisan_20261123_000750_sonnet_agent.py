"""
Library entry tsp_sonnet-sample-hidden_faisan_20261123_000750_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_sonnet-sample-hidden_faisan_20261123_000750_sonnet_agent.lean (same folder). Source: tsp_sonnet-sample-hidden_faisan_20261123_000750_sonnet_agent.

IDEA: This is an ATSP with MTZ ordering constraints, which are weak. I replace them with the lifted MTZ constraints of Desrochers and Laporte, adapted to u in [2, n] for i ≠ 1: u_i - u_j + (n-1)x_ij + (n-3)x_ji <= n-2. The constraint holds for every tour with u as positions. If x_ij=1, then u_j=u_i+1 and x_ji=0, giving n-2. If x_ji=1, then u_i=u_j+1 and x_ij=0, giving 1+n-3 = n-2. If neither arc is used, u_i-u_j <= n-2 because the range is 2..n. No optimal tour is removed, because the positions along the tour satisfy all of these. The lifting also implies the 2-cycle elimination x_ij+x_ji <= 1 for pairs not involving node 1, so I add that explicitly for pairs that include node 1 as well. The result is a tighter LP bound at a cost of about n² extra rows. Both families assume n > 2, since a 2-node tour would use both arcs between nodes 1 and 2.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
n = m._n
if n > 2:
    for i in range(1, n + 1):
        for j in range(i + 1, n + 1):
            if (i, j) in x and (j, i) in x:
                m.addConstr(x[i, j] + x[j, i] <= 1)
    for i in range(2, n + 1):
        for j in range(2, n + 1):
            if i != j and (i, j) in x:
                lhs = u[i] - u[j] + (n - 1) * x[i, j]
                if (j, i) in x:
                    lhs = lhs + (n - 3) * x[j, i]
                m.addConstr(lhs <= n - 2)
