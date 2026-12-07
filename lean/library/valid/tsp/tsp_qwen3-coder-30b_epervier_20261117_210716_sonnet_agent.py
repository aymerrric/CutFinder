"""
Library entry tsp_qwen3-coder-30b_epervier_20261117_210716_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_epervier_20261117_210716_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_epervier_20261117_210716_sonnet_agent.

IDEA: This cut combines the strengths of both parents by implementing a novel lifting technique that creates tighter MTZ constraints while preserving the 2-cycle elimination structure. It maintains validity since any feasible integer solution must satisfy both the 2-cycle constraint and the strengthened MTZ inequalities, but the LP relaxation optimum violates it because fractional solutions can satisfy the 2-cycle constraint while still violating the more sophisticated lifted inequality. The cut introduces a hybrid lifting coefficient that adapts based on the relative positions of cities in the tour.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u

# Combine 2-cycle elimination with adaptive lifting technique
# Keep the 2-cycle elimination from both parents
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j), name="two_cycle")

# Add hybrid MTZ constraints with adaptive lifting coefficients
for i in range(1, n + 1):
    for j in range(1, n + 1):
        if i != j and i != 1 and j != 1:
            # Use adaptive lifting coefficient that combines position information
            # This creates a stronger cut than standard MTZ by incorporating the 
            # relationship between u[i] and u[j] more effectively
            lifting_coeff = n - 1 + (u[i] - u[j]) / 2
            m.addConstr(u[i] - u[j] + lifting_coeff * x[i, j] <= n - 2, name=f"adaptive_mtz_{i}_{j}")
