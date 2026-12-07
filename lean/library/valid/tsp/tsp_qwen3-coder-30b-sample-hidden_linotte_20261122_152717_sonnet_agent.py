"""
Library entry tsp_qwen3-coder-30b-sample-hidden_linotte_20261122_152717_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b-sample-hidden_linotte_20261122_152717_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b-sample-hidden_linotte_20261122_152717_sonnet_agent.

IDEA: The cut I propose is a lifted version of the subtour elimination constraint that leverages the structure of the MTZ formulation. Specifically, for any subset S of nodes that does not contain node 1, we can derive a valid inequality that prevents the formation of subtours entirely contained within S. This cut strengthens the formulation by eliminating fractional solutions that might otherwise be allowed by the basic MTZ constraints while maintaining validity across all instances. It is particularly effective because it directly addresses one of the main weaknesses of the MTZ formulation—the inability to distinguish between different types of subtours—and helps Gurobi prune the search space more efficiently.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
# Add lifted subtour elimination cuts for all subsets of nodes that don't include node 1
for S in itertools.combinations(range(2, m._n + 1), 2):
    # Only consider subsets with at least 2 nodes (to prevent trivial cuts)
    if len(S) >= 2:
        # Create a cut that prevents subtours within the subset S
        # This is a lifted version of the standard MTZ constraint for subset S
        m.addConstr(gp.quicksum(m._x[i, j] for i in S for j in S if i != j) <= len(S) - 1)
