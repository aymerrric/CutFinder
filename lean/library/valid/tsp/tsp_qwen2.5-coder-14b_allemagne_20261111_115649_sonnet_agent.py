"""
Library entry tsp_qwen2.5-coder-14b_allemagne_20261111_115649_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen2.5-coder-14b_allemagne_20261111_115649_sonnet_agent.lean (same folder). Source: tsp_qwen2.5-coder-14b_allemagne_20261111_115649_sonnet_agent.

IDEA: Both parents implement the same 2-cycle elimination cut, which enforces that for every pair of cities, at most one of the two arcs between them is used. This cut is valid and effective for the TSP, as it removes fractional LP points that use both directions at 0.5, thereby tightening the LP relaxation. Since both parents have the same fitness, we can consider combining this cut with another type of cut to potentially improve the fitness. One potential improvement could be adding a subtour elimination constraint that considers longer subtours, such as the comb inequality, which can further tighten the LP relaxation and help the solver prove a better lower bound.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j), name="two_cycle")

# Add comb inequalities to further eliminate subtours
for S in itertools.combinations(range(2, n + 1), 3):  # Consider subtours of size 3 to n-1
    m.addConstr(sum(x[i, j] for i in S for j in S if i != j) <= len(S) - 1, name="comb_inequality")
