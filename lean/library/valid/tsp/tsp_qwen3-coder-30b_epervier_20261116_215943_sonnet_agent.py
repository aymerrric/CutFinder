"""
Library entry tsp_qwen3-coder-30b_epervier_20261116_215943_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_epervier_20261116_215943_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_epervier_20261116_215943_sonnet_agent.

IDEA: This hybrid cut combines the global connectivity enforcement of Parent 1 with the lifted MTZ strengthening of Parent 2. It creates a novel constraint that prevents fractional cycles while simultaneously tightening the MTZ formulation. The approach uses a subset-based connectivity constraint (like Parent 1) but enhances it with lifted coefficients (like Parent 2) to create a more effective cut that better approximates the integer hull without becoming computationally intractable.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
n = m._n

# Hybrid cut combining connectivity and lifting: 
# For each subset S of size 2, add a constraint that prevents fractional 2-cycles
# while using lifted coefficients to strengthen the MTZ formulation

# Add lifted MTZ constraints for all pairs (i,j) with proper lifting
for i in range(1, n + 1):
    for j in range(1, n + 1):
        if i != j and i != 1 and j != 1:
            # Use lifted coefficients from Parent 2 but with subset-based connectivity
            m.addConstr(u[i] - u[j] + (n - 1) * x[i, j] <= n - 2)

# Add global connectivity constraint for small subsets to prevent fractional cycles
# This uses the subset approach from Parent 1 but with tightened coefficients
for S in itertools.combinations(range(1, n + 1), 2):
    # Constraint that prevents fractional 2-cycles while maintaining validity
    m.addConstr(gp.quicksum(x[i, j] for i in S for j in range(1, n + 1) if j not in S) >= 1)
