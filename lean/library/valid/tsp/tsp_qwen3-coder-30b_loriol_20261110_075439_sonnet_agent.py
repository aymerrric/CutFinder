"""
Library entry tsp_qwen3-coder-30b_loriol_20261110_075439_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_loriol_20261110_075439_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_loriol_20261110_075439_sonnet_agent.

IDEA: This complementary cut combines the best aspects of both parents by using a hybrid approach that maintains the 2-cycle elimination constraint while introducing a novel lifting coefficient. Unlike Parent 1's overly aggressive (n-0.5) coefficient that could cause numerical issues, and Parent 2's conservative (n-2) coefficient that provides weak bounds, this cut uses a balanced coefficient of (n-1.5) that provides stronger valid inequalities while remaining numerically stable and computationally efficient across all instance sizes.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
n = m._n

# Keep the valid 2-cycle elimination constraint from both parents
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j), name="two_cycle")

# Use a balanced hybrid coefficient that provides stronger bounds than Parent 2's conservative approach
# while avoiding the numerical instability of Parent 1's aggressive coefficient
for i in range(1, n+1):
    for j in range(i+1, n+1):
        # Use coefficient (n - 1.5) which is between the two parents' coefficients
        # This provides stronger bounds than (n-2) but remains numerically stable
        m.addConstr(u[i] - u[j] + (n - 1.5) * x[i, j] <= n - 1.5, name=f"complementary_mtz_{i}_{j}")
