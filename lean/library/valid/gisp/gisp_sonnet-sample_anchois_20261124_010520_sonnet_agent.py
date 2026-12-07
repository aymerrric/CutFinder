"""
Library entry gisp_sonnet-sample_anchois_20261124_010520_sonnet_agent: claim valid, problem gisp.
Lean proof: gisp_sonnet-sample_anchois_20261124_010520_sonnet_agent.lean (same folder). Source: gisp_sonnet-sample_anchois_20261124_010520_sonnet_agent.

IDEA: Two chosen nodes joined by a permanent edge are forbidden, so the sum of x over any clique of the permanent graph is at most 1. Removal costs 1 against a weight of 100, so the optimum is close to a maximum independent set of the permanent graph, and the LP bound there is weak (x = 0.5 everywhere). For each permanent edge I greedily grow a maximal permanent clique, choosing the candidate with the most remaining common neighbours. I deduplicate the cliques and add sum x <= 1 for those of size 3 or more. This is valid for every instance, because at most one endpoint of a permanent edge can be chosen. It gives a much tighter LP bound than the pairwise edge constraints, and the number of added rows is at most the number of permanent edges.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
_adj = {i: set() for i in m._nodes}
for (_i, _j) in m._permanent:
    _adj[_i].add(_j)
    _adj[_j].add(_i)
_seen = set()
for (_i, _j) in m._permanent:
    _clq = [_i, _j]
    _cand = _adj[_i] & _adj[_j]
    while _cand:
        _v = max(_cand, key=lambda w: (len(_cand & _adj[w]), -w))
        _clq.append(_v)
        _cand = (_cand & _adj[_v])
    if len(_clq) >= 3:
        _key = frozenset(_clq)
        if _key not in _seen:
            _seen.add(_key)
            m.addConstr(gp.quicksum(m._x[_k] for _k in _clq) <= 1)
