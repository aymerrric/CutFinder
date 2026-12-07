"""
Library entry tsp_qwen3-coder-30b-sample-hidden_coucou_20261122_145649_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b-sample-hidden_coucou_20261122_145649_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b-sample-hidden_coucou_20261122_145649_sonnet_agent.

IDEA: The cut I propose is a combinatorial subtour elimination constraint that prevents small cycles from forming in the solution. This is done by adding constraints that ensure any subset of nodes of size 2 or more cannot form a cycle unless they are part of a complete tour. Specifically, for each pair of nodes, I add a constraint that limits the sum of variables connecting them to at most 1, which prevents 2-cycles (direct back-and-forth connections) and helps eliminate fractional solutions that would otherwise appear in the relaxation.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
# Add combinatorial subtour elimination constraints for pairs of nodes
for i in range(2, m._n + 1):
    for j in range(i + 1, m._n + 1):
        # Prevent direct cycles between pairs of nodes
        m.addConstr(m._x[i, j] + m._x[j, i] <= 1)
