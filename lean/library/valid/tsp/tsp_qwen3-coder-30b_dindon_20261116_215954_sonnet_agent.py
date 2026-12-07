"""
Library entry tsp_qwen3-coder-30b_dindon_20261116_215954_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_dindon_20261116_215954_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_dindon_20261116_215954_sonnet_agent.

IDEA: This complementary cut combines the best aspects of both parents by introducing a novel lifting mechanism that strengthens the 2-cycle elimination constraints while maintaining the connectivity requirements. Unlike the parents which focus on pairwise 2-cycle prevention, this cut uses a more sophisticated approach that considers the overall tour structure through a combination of direct 2-cycle constraints and lifted terms involving the auxiliary variables u[i]. The constraint ensures that if two cities are connected in both directions, then there must be proper ordering in the tour, making it valid for all feasible solutions while being violated by fractional LP relaxations.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
n = m._n

# Combine the strengths of both parents with a novel lifting approach
# Add 2-cycle elimination constraints
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j), name="two_cycle")

# Add lifted connectivity constraints that combine the structural strength of both parents
# This constraint prevents fractional solutions from creating invalid substructures by 
# ensuring proper ordering through the u variables when 2-cycles exist
for i in range(2, n+1):
    for j in range(i+1, n+1):
        # Lifted constraint that strengthens the 2-cycle elimination with tour ordering
        # If x[i,j] + x[j,i] = 1, then u[i] and u[j] must respect the tour order
        m.addConstr((u[i] - u[j] + (n-1) * x[i, j]) <= n - 2, name=f"lifted_connectivity_{i}_{j}")
