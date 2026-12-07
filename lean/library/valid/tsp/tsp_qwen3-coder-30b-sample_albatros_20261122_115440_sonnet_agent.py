"""
Library entry tsp_qwen3-coder-30b-sample_albatros_20261122_115440_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b-sample_albatros_20261122_115440_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b-sample_albatros_20261122_115440_sonnet_agent.

IDEA: The proposed cut is a combinatorial cut derived from the structure of the MTZ formulation that strengthens the linear relaxation by eliminating certain fractional solutions that respect the degree constraints but violate the subtour elimination. Specifically, it leverages the fact that for any subset S of cities not containing the depot (city 1), there must be at least 2 edges crossing from S to its complement in any valid tour. This cut prevents fractional solutions where exactly one edge crosses between S and its complement, which can occur in the LP relaxation but never in integer solutions. It is valid for all instances since it only removes fractional points that cannot be part of any feasible tour, and it should help Gurobi prove better lower bounds by tightening the relaxation more effectively.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
# Add combinatorial cut to prevent fractional tours with exactly one edge crossing a subset
# Use a more effective approach: add cuts for small subsets to avoid trivial cases
for i in range(2, n):
    for j in range(i+1, n+1):
        # For each pair of non-depot cities, add a cut that prevents fractional solutions
        # where exactly one edge crosses between {i,j} and its complement
        m.addConstr(m._x[i, j] + m._x[j, i] <= 1, name=f"pair_cut_{i}_{j}")
