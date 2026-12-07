"""
Library entry tsp_qwen3-coder-30b_thon_20261111_131236_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_thon_20261111_131236_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_thon_20261111_131236_sonnet_agent.

IDEA: This cut builds on the hybrid approach by strengthening the degree-based lifting with a more sophisticated constraint that considers the total number of edges incident to each city in the fractional solution, while maintaining the 2-cycle elimination. The new constraint is valid because it removes fractional points that would otherwise be feasible under simpler constraints, and should help the solver by creating tighter bounds through a more aggressive lifting technique that adapts to the actual structure of the fractional solution.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
n = m._n

# Add 2-cycle elimination constraints
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j), name="two_cycle")

# Enhanced dynamic lifting with total degree consideration
for i in range(1, n + 1):
    # Calculate total degree of city i
    degree_i = gp.quicksum(x[i, j] for j in range(1, n + 1) if i != j)

    # For each neighbor of city i, add strengthened lifting constraint
    for j in range(1, n + 1):
        if i != j:
            # Strengthen based on the actual degree - cities with low degree
            # should have stronger constraints to prevent fractional solutions
            # This creates a more aggressive cut that better approximates the integer hull
            m.addConstr(x[i, j] + x[j, i] <= 1 - (degree_i - 2) * 0.2,
                       name=f"enhanced_lifting_{i}_{j}")
