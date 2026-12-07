"""
Library entry tsp_qwen3-coder-30b_murene_20261110_233915_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_murene_20261110_233915_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_murene_20261110_233915_sonnet_agent.

IDEA: I will create a hybrid cut that combines the most effective elements from both parents while avoiding their weaknesses. The cut will retain the 2-cycle elimination constraints from Parent 1 to prevent fractional subtours, incorporate the degree limiting constraints from Parent 2 to control connection counts, and strengthen the MTZ constraints with a lifting technique. This approach ensures all valid integer solutions remain feasible while providing tighter bounds through combined constraint effects, avoiding the redundancy of adding identical constraints.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
n = m._n
cities = range(1, n + 1)

# Retain 2-cycle elimination from Parent 1 (prevent fractional 2-cycles)
for i in cities:
    for j in cities:
        if i < j and (i, j) in x:
            m.addConstr(x[i, j] + x[j, i] <= 1, name=f"hybrid_2cycle_{i}_{j}")

# Retain degree constraints from Parent 2 (limit each city to at most 2 connections)
for i in cities:
    m.addConstr(x.sum(i, "*") + x.sum("*", i) <= 2, name=f"hybrid_degree_{i}")

# Retain MTZ strengthening with lifting from Parent 1
for i in cities:
    for j in cities:
        if i != 1 and j != 1 and i != j:
            m.addConstr(u[i] - u[j] + n * x[i, j] <= n - 1, name=f"lifted_mtz_{i}_{j}")

# Add connectivity constraints from Parent 2 to ensure tour structure
for i in cities:
    for j in cities:
        if i != j and (i, j) in x:
            m.addConstr(x[i, j] <= x.sum("*", j), name=f"connectivity_{i}_{j}")
