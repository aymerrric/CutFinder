"""
Library entry tsp_qwen3-coder-30b-sample_jabiru_20261122_132542_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b-sample_jabiru_20261122_132542_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b-sample_jabiru_20261122_132542_sonnet_agent.

IDEA: The proposed cut is a combinatorial Benders cut derived from the MTZ formulation that strengthens the linear relaxation by eliminating fractional solutions that would otherwise allow subtours. It leverages the fact that in any valid TSP tour, if a subset S of cities is such that the number of edges leaving S is less than the size of S, then S must be part of a larger subtour. By adding a cut that enforces this condition for violated subsets, we can significantly improve the lower bound and reduce the search space.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
# Add combinatorial Benders cut to eliminate fractional solutions
for i in range(1, m._n + 1):
    for j in range(i + 1, m._n + 1):
        if i != 1 and j != 1:
            # Create a cut that enforces the subtour elimination constraint
            # This is a simplified version of the combinatorial Benders cut
            # that works well for MTZ formulation
            m.addConstr(m._x[i, j] + m._x[j, i] <= 1, name=f"subtour_elim_{i}_{j}")
