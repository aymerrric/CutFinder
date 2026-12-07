"""
Library entry mcnd_muse-spark-1.3-contributor-recall_linotte_20261123_154250_sonnet_agent: claim safe, problem mcnd.
Lean proof: mcnd_muse-spark-1.3-contributor-recall_linotte_20261123_154250_sonnet_agent.lean (same folder). Source: mcnd_muse-spark-1.3-contributor-recall_linotte_20261123_154250_sonnet_agent.

IDEA: The textbook disaggregated strong linking x[i,j,k]<=min(u[i,j],d[k])y[i,j] is valid for an optimal solution because aggregated capacity gives x<=u y and, all c>0 so any directed cycle of a commodity can be cancelled for strictly lower cost, some optimum is cycle-free with x<=d[k], hence x<=min(u,d[k])y when y is binary. Restricted to arcs incident to the commodity's own origin and destination it stays valid and becomes very light: every unit of demand must leave O[k] and enter D[k], so fractional LP buys that outflow/inflow on small-capacity direct arcs with y=total-flow/u<<1 while the strong cap needs y>=x[k]/d[k], forcing y to 1 when the arc is used. Adding it only where u>d[k], where it strictly dominates the aggregated capacity, gives at most 2|K| times degree sparse rows that directly lift the large-f fixed-cost lower bound.

Note from a counterexample search: this cut removes a feasible point (instance tiny_mcnd_cycle_1, row `1 x[1,2,1] + -4 y[1,2] <= 0`), so it is NOT valid. Do not try `cut_valid`: prove `theorem cut_safe : formulation.SafeCut Cut` (the cut keeps at least one optimal solution).
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
_out = {}
_in = {}
for (_i, _j) in m._A:
    _out.setdefault(_i, []).append(_j)
    _in.setdefault(_j, []).append(_i)
for _k in m._K:
    _dk = m._d[_k]
    _o = m._O[_k]
    _t = m._D[_k]
    for _j in _out.get(_o, []):
        if m._u[_o, _j] > _dk:
            m.addConstr(m._x[_o, _j, _k] <= _dk * m._y[_o, _j])
    for _i in _in.get(_t, []):
        if m._u[_i, _t] > _dk:
            m.addConstr(m._x[_i, _t, _k] <= _dk * m._y[_i, _t])
