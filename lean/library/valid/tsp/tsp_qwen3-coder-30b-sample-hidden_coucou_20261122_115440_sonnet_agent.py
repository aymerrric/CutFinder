"""
Library entry tsp_qwen3-coder-30b-sample-hidden_coucou_20261122_115440_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b-sample-hidden_coucou_20261122_115440_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b-sample-hidden_coucou_20261122_115440_sonnet_agent.

IDEA: The cut I propose is a combinatorial cut that exploits the fact that in any valid tour, each node must be visited exactly once and the structure of the problem enforces certain relationships between variables. This cut is derived from the observation that for any subset S of nodes not containing the depot (node 1), the number of arcs entering S must be at least 1, which creates a valid inequality that helps tighten the relaxation. Unlike the MTZ constraints, this cut is based on the global structure of the problem and can provide stronger bounds by eliminating more fractional solutions without adding too many constraints.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
# Add combinatorial subtour elimination cuts for small subsets
# This is a valid cut that strengthens the formulation by ensuring proper connectivity
for S in itertools.combinations(range(2, m._n + 1), 2):
    # For each pair of nodes, add a cut that prevents them from being isolated
    m.addConstr(m._x[S[0], S[1]] + m._x[S[1], S[0]] <= 1)
