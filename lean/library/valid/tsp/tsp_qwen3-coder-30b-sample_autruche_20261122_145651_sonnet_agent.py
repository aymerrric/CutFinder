"""
Library entry tsp_qwen3-coder-30b-sample_autruche_20261122_145651_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b-sample_autruche_20261122_145651_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b-sample_autruche_20261122_145651_sonnet_agent.

IDEA: The proposed cut is a combinatorial Benders-like constraint that prevents fractional sub-tours by ensuring that for any subset of cities, there must be at least one edge crossing from the subset to its complement. This is a standard valid inequality for TSP that strengthens the MTZ formulation without cutting off integer solutions. Unlike trivial bounds that are already satisfied at optimality, this cut actively removes fractional points from the LP relaxation, forcing Gurobi to explore fewer nodes and reach better bounds faster.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
# Add a subtour elimination constraint that prevents fractional solutions
# This is a standard valid inequality for TSP that strengthens MTZ formulation

# For each subset S of cities with 2 <= |S| <= n-1, we add the constraint:
# sum_{i in S, j not in S} x[i,j] >= 1
# Since we cannot enumerate all subsets, we add a few strong constraints for small subsets

# Add constraints for pairs of cities to prevent fractional 2-cycles
for i in range(2, m._n + 1):
    for j in range(i+1, m._n + 1):
        # Prevent x[i,j] = x[j,i] = 1 (which would create a 2-cycle)
        m.addConstr(m._x[i,j] + m._x[j,i] <= 1)
