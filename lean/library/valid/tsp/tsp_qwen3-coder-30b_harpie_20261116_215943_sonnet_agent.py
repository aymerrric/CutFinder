"""
Library entry tsp_qwen3-coder-30b_harpie_20261116_215943_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_harpie_20261116_215943_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_harpie_20261116_215943_sonnet_agent.

IDEA: Degree constraint enforcement: This cut leverages the fundamental property that in any valid TSP tour, each city must have exactly degree 2 (one incoming and one outgoing arc). We can create a valid inequality by enforcing that for any subset of cities S, the number of arcs leaving S must be at least 2. However, we need to be more careful - since we're using the MTZ formulation, we know each city has exactly one incoming and one outgoing arc, so we can add constraints that ensure this structure is maintained in fractional solutions by enforcing that certain combinations of variables cannot all be zero simultaneously.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
n = m._n
# Add degree constraints that are valid for any TSP solution
# For each city i, we know that sum of x[i,j] over all j is 1 (outgoing arcs)
# and sum of x[j,i] over all j is 1 (incoming arcs)
# We can add constraints that ensure this structure is maintained in fractional solutions
# Add constraint that for any two cities i,j, if we have x[i,j] = 1, then there must be some k such that x[j,k] = 1
for i in range(1, n+1):
    for j in range(1, n+1):
        if i != j:
            # Add constraint ensuring if x[i,j] is used, then there's a valid continuation
            m.addConstr(
                gp.quicksum(x[j, k] for k in range(1, n+1) if k != i and k != j) >= x[i, j],
                name=f"degree_{i}_{j}"
            )
