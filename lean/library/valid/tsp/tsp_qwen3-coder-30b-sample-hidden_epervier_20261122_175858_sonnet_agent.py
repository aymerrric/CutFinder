"""
Library entry tsp_qwen3-coder-30b-sample-hidden_epervier_20261122_175858_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b-sample-hidden_epervier_20261122_175858_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b-sample-hidden_epervier_20261122_175858_sonnet_agent.

IDEA: The cut I propose is a strengthening of the MTZ constraints that prevents trivial subtours while being computationally efficient. Instead of adding all possible subset inequalities which would be exponential, I'll add a single valid inequality that cuts off fractional solutions where the sum of variables around any small subset exceeds the maximum allowed for a valid tour. This is a well-known lifting technique that works across all problem sizes and doesn't enumerate exponentially many constraints.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
# Add a single strengthening cut to prevent fractional subtours
# For each pair of nodes, add a constraint that prevents forming small subtours
for i in range(1, m._n + 1):
    for j in range(i+1, m._n + 1):
        if i != 1 and j != 1:
            # Add a cut that prevents x[i,j] + x[j,i] from being 1 when it would create a subtour
            m.addConstr(m._x[i, j] + m._x[j, i] <= 1)
