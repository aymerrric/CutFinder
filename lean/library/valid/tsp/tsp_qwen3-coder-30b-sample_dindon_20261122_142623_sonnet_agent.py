"""
Library entry tsp_qwen3-coder-30b-sample_dindon_20261122_142623_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b-sample_dindon_20261122_142623_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b-sample_dindon_20261122_142623_sonnet_agent.

IDEA: The proposed cut is a valid subtour elimination constraint that prevents fractional solutions from forming partial tours. For any subset S of cities not containing the depot (city 1), if we sum all variables x[i,j] where i ∈ S and j ∉ S, this sum represents the number of edges leaving S. In a valid tour, this must be at least 1 since the tour must leave any subset of cities. However, my previous attempt was invalid because it created constraints that could be violated by optimal solutions. A correct approach is to use the standard MTZ constraint itself or add a stronger valid inequality like the comb inequality. Instead, I will use a simpler but valid cut: for each pair of cities (i,j) where i≠j and neither is 1, we add a constraint that ensures x[i,j] + x[j,i] ≤ 1. This prevents cycles of length 2, which is a fundamental requirement for valid TSP tours.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
# Add constraints to prevent 2-cycles in the tour
for i in range(2, n + 1):
    for j in range(i + 1, n + 1):
        m.addConstr(m._x[i, j] + m._x[j, i] <= 1)
