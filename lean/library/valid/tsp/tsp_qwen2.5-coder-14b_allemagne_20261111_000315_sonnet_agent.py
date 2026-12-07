"""
Library entry tsp_qwen2.5-coder-14b_allemagne_20261111_000315_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen2.5-coder-14b_allemagne_20261111_000315_sonnet_agent.lean (same folder). Source: tsp_qwen2.5-coder-14b_allemagne_20261111_000315_sonnet_agent.

IDEA: The new cut aims to improve the model by introducing a constraint that ensures the total number of arcs leaving any subset of cities is at least proportional to the size of that subset. This constraint is derived from the observation that in any feasible TSP solution, the number of arcs leaving a subset of cities should be balanced with the size of that subset. Specifically, for any subset \( S \) of cities, the number of arcs leaving \( S \) should be at least \( \frac{|S|}{2} \). This ensures that no subset is overly isolated, which can help in tightening the LP relaxation. The cut is valid for any instance size and maintains the balance between computational efficiency and optimality gap reduction.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
n = m._n
cities = range(1, n + 1)

# Define a threshold for subset size
min_subset_size = 2

# Add balanced cut constraints
for S in itertools.combinations(cities, min_subset_size):
    S = set(S)
    comp1 = S
    comp2 = set(cities) - S
    if len(comp1) > 1 and len(comp2) > 1:
        threshold = len(comp1) // 2
        m.addConstr(gp.quicksum(x[i, j] for i in comp1 for j in comp2) >= threshold, name=f"balanced_cut")
        m.addConstr(gp.quicksum(x[i, j] for i in comp2 for j in comp1) >= threshold, name=f"balanced_cut_reverse")
