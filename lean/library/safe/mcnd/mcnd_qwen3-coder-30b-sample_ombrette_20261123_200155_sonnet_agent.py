"""
Library entry mcnd_qwen3-coder-30b-sample_ombrette_20261123_200155_sonnet_agent: claim safe, problem mcnd.
Lean proof: mcnd_qwen3-coder-30b-sample_ombrette_20261123_200155_sonnet_agent.lean (same folder). Source: mcnd_qwen3-coder-30b-sample_ombrette_20261123_200155_sonnet_agent.

IDEA: The proposed cut is a valid inequality that strengthens the formulation by enforcing that if an arc is used to carry flow for any commodity, it must be open. This is captured by the constraint sum_k x[i,j,k] <= M * y[i,j] where M is a large enough constant (e.g., sum of all demands). This cut helps Gurobi quickly eliminate fractional solutions where arcs are marked as closed but still carry flow, thereby improving the LP relaxation and reducing the optimality gap faster.

Note from a counterexample search: this cut removes a feasible point (instance tiny_mcnd_cycle_1, row `1 x[1,2,1] + -4 y[1,2] <= 0`), so it is NOT valid. Do not try `cut_valid`: prove `theorem cut_safe : formulation.SafeCut Cut` (the cut keeps at least one optimal solution).
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
M = sum(m._d.values())
m.addConstrs((gp.quicksum(m._x[i, j, k] for k in m._K) <= M * m._y[i, j] for (i, j) in m._A), name="arc_opening")
