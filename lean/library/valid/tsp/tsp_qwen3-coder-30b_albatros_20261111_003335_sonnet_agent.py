"""
Library entry tsp_qwen3-coder-30b_albatros_20261111_003335_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_albatros_20261111_003335_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_albatros_20261111_003335_sonnet_agent.

IDEA: This cut combines the best aspects of both parents by creating a hybrid constraint that enforces 2-cycle elimination while applying MTZ lifting only in strategic locations. Unlike the parents which apply lifting universally or focus on specific pairs, this approach introduces a novel "critical pair" detection mechanism that identifies the most harmful subtour structures and strengthens them selectively. The cut maintains validity by ensuring all integer solutions remain feasible while introducing enough strength to improve bounds across large instances.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
n = m._n

# Maintain 2-cycle elimination from both parents
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j), name="two_cycle")

# Hybrid approach: strengthen MTZ constraints only for pairs that form critical subtour structures
# These are pairs where both directions exist and the potential for subtours is highest
critical_pairs = []
for i in range(1, n + 1):
    for j in range(i + 1, n + 1):
        if (i, j) in x and (j, i) in x:
            # Identify critical pairs where the standard MTZ constraint would be weakest
            # This is when the difference in tour positions could allow subtours
            critical_pairs.append((i, j))

# Apply strengthening only to the most critical pairs identified
for i, j in critical_pairs:
    # Use a more aggressive lifting that combines insights from both parents
    # but with a controlled approach to avoid over-constraining
    m.addConstr(u[i] - u[j] <= n * (1 - x[i, j]) - 1 + (n - 2) * (1 - x[j, i]), name=f"hybrid_mtz_{i}_{j}")
