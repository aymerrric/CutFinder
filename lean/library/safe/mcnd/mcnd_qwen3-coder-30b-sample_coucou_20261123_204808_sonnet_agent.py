"""
Library entry mcnd_qwen3-coder-30b-sample_coucou_20261123_204808_sonnet_agent: claim safe, problem mcnd.
Lean proof: mcnd_qwen3-coder-30b-sample_coucou_20261123_204808_sonnet_agent.lean (same folder). Source: mcnd_qwen3-coder-30b-sample_coucou_20261123_204808_sonnet_agent.

IDEA: The proposed cut is a valid inequality that strengthens the formulation by enforcing that the total flow on any arc cannot exceed the sum of demands of all commodities, weighted by whether that arc is open. This helps tighten the LP relaxation and improves the lower bound by preventing overly optimistic fractional solutions where arcs carry more flow than the combined demand of commodities using them. It's valid for all instances because it only restricts the flow variables based on commodity demands and arc availability, and doesn't remove any integer feasible solutions.

Note from a counterexample search: this cut removes a feasible point (instance tiny_mcnd_cycle_1, row `1 x[1,2,1] + -4 y[1,2] <= 0`), so it is NOT valid. Do not try `cut_valid`: prove `theorem cut_safe : formulation.SafeCut Cut` (the cut keeps at least one optimal solution).
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
# Add a cut to strengthen the formulation by bounding total flow on each arc
# This is a valid inequality that prevents excessive flow on arcs
for (i, j) in A:
    # Total flow on arc (i,j) should not exceed sum of all demands times binary variable
    # This is a valid cut that strengthens the relaxation without removing integer solutions
    m.addConstr(gp.quicksum(m._x[i, j, k] for k in K) <= gp.quicksum(m._d[k] * m._y[i, j] for k in K), name=f"cut_{i}_{j}")
