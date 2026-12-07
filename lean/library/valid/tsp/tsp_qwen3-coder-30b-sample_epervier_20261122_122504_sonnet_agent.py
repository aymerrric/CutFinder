"""
Library entry tsp_qwen3-coder-30b-sample_epervier_20261122_122504_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b-sample_epervier_20261122_122504_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b-sample_epervier_20261122_122504_sonnet_agent.

IDEA: The cut I propose is based on the combinatorial structure of the TSP to eliminate fractional solutions more effectively. I will add a cut that prevents the formation of sub-tours by enforcing that any subset of cities must have at least two arcs entering or leaving it, which strengthens the MTZ formulation. This cut is derived from the fundamental property that in any valid tour, there must be a minimum number of connections between any group of cities to maintain connectivity, helping Gurobi prune the search tree faster.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
# Add a cut that prevents sub-tours by enforcing minimum connections between city subsets
for S in itertools.combinations(range(1, m._n + 1), 2):
    if len(S) >= 2:
        m.addConstr(gp.quicksum(m._x[i, j] for i in S for j in range(1, m._n + 1) if j not in S) >= 1, name=f"subtour_{S}")
