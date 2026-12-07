"""
Library entry tsp_muse-spark-1.3-contributor-recall_epervier_20261122_152711_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_muse-spark-1.3-contributor-recall_epervier_20261122_152711_sonnet_agent.lean (same folder). Source: tsp_muse-spark-1.3-contributor-recall_epervier_20261122_152711_sonnet_agent.

IDEA: Standard textbook degree argument: for n>2 every tour enters each city once from a predecessor and leaves once to a distinct successor, so the two incident costs at i are at least the minimum of c[k,i]+c[i,j] over distinct k,j != i. This holds for any costs and removes no tour, but the MTZ LP puts x[k,i]=x[i,k]=1 on the single nearest neighbour to get 2*min, i.e. a fractional 2-cycle, violating the distinctness requirement. The n per-node rows force two distinct neighbours and lift the weak MTZ bound with negligible overhead.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
if n > 2:
    for i in range(1, n + 1):
        bi1 = float('inf'); ai1 = -1; bi2 = float('inf')
        bo1 = float('inf'); ao1 = -1; bo2 = float('inf')
        for j in range(1, n + 1):
            if j == i:
                continue
            ci = c[j, i]
            if ci < bi1:
                bi2 = bi1; bi1 = ci; ai1 = j
            elif ci < bi2:
                bi2 = ci
            co = c[i, j]
            if co < bo1:
                bo2 = bo1; bo1 = co; ao1 = j
            elif co < bo2:
                bo2 = co
        if ai1 != ao1:
            best = bi1 + bo1
        else:
            best = bi1 + bo2 if bi1 + bo2 < bi2 + bo1 else bi2 + bo1
        m.addConstr(gp.quicksum(c[j, i] * x[j, i] for j in range(1, n + 1) if j != i) + gp.quicksum(c[i, j] * x[i, j] for j in range(1, n + 1) if j != i) >= best, name=f"deg2_{i}")
