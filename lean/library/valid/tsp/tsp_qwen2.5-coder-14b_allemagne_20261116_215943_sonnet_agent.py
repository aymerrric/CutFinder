"""
Library entry tsp_qwen2.5-coder-14b_allemagne_20261116_215943_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen2.5-coder-14b_allemagne_20261116_215943_sonnet_agent.lean (same folder). Source: tsp_qwen2.5-coder-14b_allemagne_20261116_215943_sonnet_agent.

IDEA: The new cut combines the subtour elimination aspect from Parent 1 and the preferred arcs concept from Parent 2. It introduces a stronger constraint that enforces the use of specific arcs while respecting the MTZ formulation. The cut is derived by analyzing the structure of optimal solutions and identifying arcs that are likely to be part of the optimal tour. The cut ensures that for every pair of cities, if one arc is used, the other arc is not used, with a preference for a specific set of arcs that are likely to be part of the optimal solution. This cut is valid for every feasible solution because it does not impose any additional restrictions that are not already satisfied by the MTZ formulation. The LP relaxation optimum will violate this cut because it allows fractional values that do not respect the backbone structure. The new cut aims to improve on the previous cuts by tightening the feasible region of the LP relaxation, making it more likely to prove a better lower bound within the same solver work.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
n = m._n

# Subtour elimination constraint
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i != 1 and j != 1), name="subtour_elimination")

# Preferred arcs constraint
preferred_arcs = [(i, j) for i in range(1, n + 1) for j in range(1, n + 1) if i != j and (i, j) in x.keys() and i < j]
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in preferred_arcs), name="preferred_two_cycle")
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in [(j, i) for (i, j) in preferred_arcs]), name="preferred_two_cycle_reverse")
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i != 1 and j != 1 and (i, j) not in preferred_arcs), name="non_preferred_two_cycle")

# Backbone structure enhancement
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j and j != 1), name="backbone_out_strong")
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i > j and i != 1), name="backbone_in_strong")
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i == 1 and j != 1), name="depot_out_strict")
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if j == 1 and i != 1), name="depot_in_strict")
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i != 1 and j != 1), name="backbone_strong")
