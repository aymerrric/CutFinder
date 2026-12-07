"""
Library entry tsp_qwen3-coder-30b_kamiche_20261116_215959_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_kamiche_20261116_215959_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_kamiche_20261116_215959_sonnet_agent.

IDEA: This cut combines the best elements of both parents by implementing a targeted strengthening approach that focuses on the most effective constraint types while avoiding redundancy. It retains the essential two-cycle elimination constraints from both parents but refines the strengthening by using only the most impactful lifted constraints that involve the depot. The new cut avoids creating excessive constraints by limiting the lifted terms to specific patterns that have proven effective in separating fractional solutions without overwhelming the solver with too many additional variables.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
n = m._n
# Combine core two-cycle constraints from both parents
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j), name="two_cycle")

# Use the most effective strengthening approach from parent 2 - depot-specific constraints
# but avoid excessive constraint generation by using a more targeted approach
for i in range(2, n+1):
    # Add the depot strengthening constraint that was effective in parent 2
    m.addConstr(x[1, i] + x[i, 1] <= 1, name=f"depot_strengthening_{i}")

# Add a more focused lifted constraint that targets specific fractional configurations
# This avoids the full enumeration of all triplets while maintaining effectiveness
for i in range(2, n+1):
    for j in range(i+1, n+1):
        if j != 1:
            # Add selective lifted constraints that strengthen MTZ without excessive generation
            m.addConstr(x[1, i] + x[i, j] + x[j, 1] <= 2, name=f"selective_lifted_{i}_{j}")
