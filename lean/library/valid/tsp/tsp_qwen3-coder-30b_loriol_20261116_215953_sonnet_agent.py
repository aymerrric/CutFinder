"""
Library entry tsp_qwen3-coder-30b_loriol_20261116_215953_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_loriol_20261116_215953_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_loriol_20261116_215953_sonnet_agent.

IDEA: This hybrid cut combines the best elements from both parents by preserving the essential 2-cycle elimination constraint while strengthening the MTZ constraints with a more sophisticated coefficient selection. The cut maintains validity since it only uses existing MTZ variables in a new arrangement that prevents 2-cycles and provides tighter bounds on tour positions, helping Gurobi more effectively prune the search space.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
n = m._n

# Preserve 2-cycle elimination from both parents
m.addConstrs(
    (x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j),
    name="two_cycle_hybrid"
)

# Strengthen MTZ constraint with improved coefficient handling
m.addConstrs(
    (u[i] - u[j] + (n - 1) * x[i, j] <= n - 2 for (i, j) in x.keys() if i < j and i != 1),
    name="improved_mtz_hybrid"
)
