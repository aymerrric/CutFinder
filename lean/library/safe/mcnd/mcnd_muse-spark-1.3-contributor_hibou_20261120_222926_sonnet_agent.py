"""
Library entry mcnd_muse-spark-1.3-contributor_hibou_20261120_222926_sonnet_agent: claim safe, problem mcnd.
Lean proof: mcnd_muse-spark-1.3-contributor_hibou_20261120_222926_sonnet_agent.lean (same folder). Source: mcnd_muse-spark-1.3-contributor_hibou_20261120_222926_sonnet_agent.

IDEA: Intersection of the two parents keeps their common valid core and drops duplicated bloat: rounded cut covers sum y>=k on singletons and all pairs where open capacity must cover Dout/Din, per-arc origin/destination knapsacks sum_H x<=B_H y, per-commodity strong linking x<=d[k]y, and full disaggregation on huge-capacity backbone arcs. If y=0 capacity forces all x=0, if y=1 a cost-positive optimum can be cycle-cancelled to cycle-free so each flow is at most d[k] and any origin/destination bundle at most its demand sum, and any S-cut outflow/inflow is at least Dout/Din so at least the smallest k whose k largest cut capacities cover Dout/Din must be open, valid for the stored optimum; the LP sets y=flow/u so on backbone u=total demand y=flow/u<<flow/d and on terminal/small cuts sum flow/u<<k, violating maxima, bundles and covers. Backbone arcs get full x<=d[k]y for all k, non-backbone arcs get one Bc/O/D bundle and only large-ratio terminal links u>1.5d[k] plus a max-d fallback, so strength is kept with O(n^2+K deg) rows.

Note from a counterexample search: this cut removes a feasible point (instance tiny_mcnd_cycle_1, row `1 x[1,2,1] + -4 y[1,2] <= 0`), so it is NOT valid. Do not try `cut_valid`: prove `theorem cut_safe : formulation.SafeCut Cut` (the cut keeps at least one optimal solution).
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
y = m._y
N = m._N
A = m._A
K = m._K
u = m._u
d = m._d
O = m._O
D = m._D
_succ = {v: [] for v in N}
_pred = {v: [] for v in N}
for (_i, _j) in A:
    _succ[_i].append(_j)
    _pred[_j].append(_i)
_byO = {v: [] for v in N}
_byD = {v: [] for v in N}
for _k in K:
    _byO[O[_k]].append(_k)
    _byD[D[_k]].append(_k)
_sumO = {v: sum(d[_k] for _k in _byO[v]) for v in N}
_sumD = {v: sum(d[_k] for _k in _byD[v]) for v in N}
_tot = sum(d[_k] for _k in K)
_back = set()
for (_i, _j) in A:
    if u[_i, _j] >= _tot - 1e-6:
        _back.add((_i, _j))
for _v in N:
    _Dout = 0.0
    for _k in _byO[_v]:
        if D[_k] != _v:
            _Dout += d[_k]
    _Din = 0.0
    for _k in _byD[_v]:
        if O[_k] != _v:
            _Din += d[_k]
    _cout = [(_v, _j) for _j in _succ[_v] if _j != _v]
    _cin = [(_i, _v) for _i in _pred[_v] if _i != _v]
    if _Dout > 1e-9 and _cout:
        _us = sorted([u[_a, _b] for (_a, _b) in _cout], reverse=True)
        _s = 0.0
        _need = len(_us)
        for _t, _vv in enumerate(_us, start=1):
            _s += _vv
            if _s + 1e-9 >= _Dout:
                _need = _t
                break
        if _need >= 1 and _need <= len(_cout):
            m.addConstr(gp.quicksum(y[_a, _b] for (_a, _b) in _cout) >= _need, name=f"mxCardOutS[{_v}]")
    if _Din > 1e-9 and _cin:
        _us = sorted([u[_a, _b] for (_a, _b) in _cin], reverse=True)
        _s = 0.0
        _need = len(_us)
        for _t, _vv in enumerate(_us, start=1):
            _s += _vv
            if _s + 1e-9 >= _Din:
                _need = _t
                break
        if _need >= 1 and _need <= len(_cin):
            m.addConstr(gp.quicksum(y[_a, _b] for (_a, _b) in _cin) >= _need, name=f"mxCardInS[{_v}]")
_n = len(N)
for _ai in range(_n):
    for _bi in range(_ai + 1, _n):
        _a = N[_ai]
        _b = N[_bi]
        _Dout = 0.0
        _Din = 0.0
        for _k in K:
            _oin = (O[_k] == _a or O[_k] == _b)
            _din = (D[_k] == _a or D[_k] == _b)
            if _oin and not _din:
                _Dout += d[_k]
            if _din and not _oin:
                _Din += d[_k]
        if _Dout > 1e-9:
            _cout = [(i, j) for (i, j) in A if (i == _a or i == _b) and (j != _a and j != _b)]
            if _cout:
                _us = sorted([u[_a1, _b1] for (_a1, _b1) in _cout], reverse=True)
                _s = 0.0
                _need = len(_us)
                for _t, _vv in enumerate(_us, start=1):
                    _s += _vv
                    if _s + 1e-9 >= _Dout:
                        _need = _t
                        break
                if _need >= 1 and _need <= len(_cout):
                    m.addConstr(gp.quicksum(y[_a1, _b1] for (_a1, _b1) in _cout) >= _need, name=f"mxCardOutP[{_a},{_b}]")
        if _Din > 1e-9:
            _cin = [(i, j) for (i, j) in A if (j == _a or j == _b) and (i != _a and i != _b)]
            if _cin:
                _us = sorted([u[_a1, _b1] for (_a1, _b1) in _cin], reverse=True)
                _s = 0.0
                _need = len(_us)
                for _t, _vv in enumerate(_us, start=1):
                    _s += _vv
                    if _s + 1e-9 >= _Din:
                        _need = _t
                        break
                if _need >= 1 and _need <= len(_cin):
                    m.addConstr(gp.quicksum(y[_a1, _b1] for (_a1, _b1) in _cin) >= _need, name=f"mxCardInP[{_a},{_b}]")
_added = set()
for (_i, _j) in _back:
    _uj = u[_i, _j]
    for _k in K:
        if d[_k] < _uj - 1e-9:
            m.addConstr(x[_i, _j, _k] <= d[_k] * y[_i, _j], name=f"mxBack[{_i},{_j},{_k}]")
            _added.add((_i, _j, _k))
for (_i, _j) in A:
    if (_i, _j) in _back:
        continue
    _uj = u[_i, _j]
    _Ho = _byO[_i]
    _Hd = _byD[_j]
    if _Ho or _Hd:
        _both = 0.0
        for _k in _Ho:
            if D[_k] == _j:
                _both += d[_k]
        _Bc = _sumO[_i] + _sumD[_j] - _both
        if _Bc > 1e-9 and _Bc < _uj - 1e-9:
            _Hs = set(_Ho)
            _Hs.update(_Hd)
            m.addConstr(gp.quicksum(x[_i, _j, _k] for _k in _Hs) <= _Bc * y[_i, _j], name=f"mxBundC[{_i},{_j}]")
        else:
            if _sumO[_i] > 1e-9 and _sumO[_i] < _uj - 1e-9 and _Ho:
                m.addConstr(gp.quicksum(x[_i, _j, _k] for _k in _Ho) <= _sumO[_i] * y[_i, _j], name=f"mxBundO[{_i},{_j}]")
            if _sumD[_j] > 1e-9 and _sumD[_j] < _uj - 1e-9 and _Hd:
                m.addConstr(gp.quicksum(x[_i, _j, _k] for _k in _Hd) <= _sumD[_j] * y[_i, _j], name=f"mxBundD[{_i},{_j}]")
        _candO = [_k for _k in _Ho if d[_k] < _uj - 1e-9]
        if _candO:
            _strongO = [_k for _k in _candO if _uj > 1.5 * d[_k]]
            if _strongO:
                for _k in _strongO:
                    if (_i, _j, _k) in _added:
                        continue
                    m.addConstr(x[_i, _j, _k] <= d[_k] * y[_i, _j], name=f"mxTermO[{_i},{_j},{_k}]")
                    _added.add((_i, _j, _k))
            else:
                _km = max(_candO, key=lambda _k: d[_k])
                if (_i, _j, _km) not in _added:
                    m.addConstr(x[_i, _j, _km] <= d[_km] * y[_i, _j], name=f"mxMaxO[{_i},{_j},{_km}]")
                    _added.add((_i, _j, _km))
        _candD = [_k for _k in _Hd if d[_k] < _uj - 1e-9]
        if _candD:
            _strongD = [_k for _k in _candD if _uj > 1.5 * d[_k]]
            if _strongD:
                for _k in _strongD:
                    if (_i, _j, _k) in _added:
                        continue
                    m.addConstr(x[_i, _j, _k] <= d[_k] * y[_i, _j], name=f"mxTermD[{_i},{_j},{_k}]")
                    _added.add((_i, _j, _k))
            else:
                _km = max(_candD, key=lambda _k: d[_k])
                if (_i, _j, _km) not in _added:
                    m.addConstr(x[_i, _j, _km] <= d[_km] * y[_i, _j], name=f"mxMaxD[{_i},{_j},{_km}]")
                    _added.add((_i, _j, _km))
