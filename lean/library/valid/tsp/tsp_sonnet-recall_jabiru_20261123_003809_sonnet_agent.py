"""
Library entry tsp_sonnet-recall_jabiru_20261123_003809_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_sonnet-recall_jabiru_20261123_003809_sonnet_agent.lean (same folder). Source: tsp_sonnet-recall_jabiru_20261123_003809_sonnet_agent.

IDEA: These are generalized subtour elimination constraints (Dantzig-Fulkerson-Johnson, x(S) <= |S|-1) on "Prim-grown" clusters, not on nearest-neighbour balls. For each city i, a cluster grows by repeatedly adding the city closest to the current set, which gives nested sets of sizes 3 to 12. A Hamiltonian cycle uses at most |S|-1 arcs inside any proper subset S, so no tour is removed for any data. The MTZ LP relaxation behaves like an assignment relaxation: it picks cheap, nearly disjoint cycles (2-cycles at x=1, triangles, and unions of them) among mutually close cities. A connected cluster grown this way tends to be exactly the union of such cycles, so its x(S) equals |S| and the cut is violated. The rows are deduplicated, so there are about 10n of them and the model stays light. The cuts are skipped when n < 14, so that |S| < n always holds.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
_n = m._n
_x = m._x
if _n >= 14:
    _cities = list(range(1, _n + 1))
    _seen = set()
    for _i in _cities:
        _S = [_i]
        _inS = {_i}
        _d = {j: c[_i, j] + c[j, _i] for j in _cities if j != _i}
        while len(_S) < 12:
            _best = min(_d, key=_d.get)
            _S.append(_best)
            _inS.add(_best)
            del _d[_best]
            for j in _d:
                _v = c[_best, j] + c[j, _best]
                if _v < _d[j]:
                    _d[j] = _v
            if len(_S) >= 3:
                _key = frozenset(_S)
                if _key not in _seen:
                    _seen.add(_key)
                    m.addConstr(
                        gp.quicksum(_x[a, b] for a in _S for b in _S if a != b)
                        <= len(_S) - 1,
                        name=f"prim_sec_{_i}_{len(_S)}",
                    )
