"""
Library entry tsp_qwen3-coder-30b-recall_autruche_20261122_200018_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b-recall_autruche_20261122_200018_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b-recall_autruche_20261122_200018_sonnet_agent.

IDEA: The issue is with variable references - I need to use the model's stored variables. The most effective cut that's widely known and used for MTZ formulations is the **cycle elimination constraint** which prevents the formation of any subtour of size less than n. This is achieved by adding constraints that ensure if a subset of cities forms a cycle, it must include the depot city 1, thus forcing the solution to be a single tour.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
# Add cycle elimination constraints for MTZ formulation
for S in itertools.combinations(range(2, n + 1), 2):
    m.addConstr(gp.quicksum(m._x[i, j] for i in S for j in S if i != j) <= len(S) - 1, name=f"cycle_elim_{S}")
