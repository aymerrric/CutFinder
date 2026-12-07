"""
Library entry mcnd_muse-spark-1.3-contributor-sample_bengali_20261123_154250_sonnet_agent: claim safe, problem mcnd.
Lean proof: mcnd_muse-spark-1.3-contributor-sample_bengali_20261123_154250_sonnet_agent.lean (same folder). Source: mcnd_muse-spark-1.3-contributor-sample_bengali_20261123_154250_sonnet_agent.

IDEA: The disaggregated capacity (strong linking) $x_{ij}^k\le \min(u_{ij},d_k)y_{ij}$ is valid for a cost-optimal solution because unit costs are positive so some optimal is cycle-free and then $x_{ij}^k\le d_k$, and $x_{ij}^k>0$ forces $y_{ij}=1$; it is much stronger than the aggregated $ \sum_k x_{ij}^k\le u_{ij}y_{ij}$ on the huge cycle arcs with $u_{ij}=$ total demand where the LP can use $y_{ij}=$ flow$/u_{ij}\ll 1$, and on first/last-hop arcs where it forces the actually used outgoing arc of $O_k$ and incoming arc of $D_k$ to $1$ instead of letting the $y$-only cardinality $\sum y\ge 1$ be satisfied on a cheap unused arc. Adding it only for huge arcs fully and for small arcs only for $O_k=i$ or $D_k=j$ with $d_k<u_{ij}$ (otherwise implied by the aggregated capacity) keeps only a few thousand very sparse rows with most of the bound gain.

Note from a counterexample search: this cut removes a feasible point (instance tiny_mcnd_cycle_1, row `1 x[1,2,1] + -4 y[1,2] <= 0`), so it is NOT valid. Do not try `cut_valid`: prove `theorem cut_safe : formulation.SafeCut Cut` (the cut keeps at least one optimal solution).
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
_totD = sum(m._d[k] for k in m._K)
_thr = _totD * 0.5
_byO = {}
_byD = {}
for _k in m._K:
    _byO.setdefault(m._O[_k], []).append(_k)
    _byD.setdefault(m._D[_k], []).append(_k)
_S = set()
for (_i, _j) in m._A:
    _uij = m._u[_i, _j]
    if _uij > _thr:
        for _k in m._K:
            if m._d[_k] < _uij:
                _S.add((_i, _j, _k))
    else:
        for _k in _byO.get(_i, ()):
            if m._d[_k] < _uij:
                _S.add((_i, _j, _k))
        for _k in _byD.get(_j, ()):
            if m._d[_k] < _uij:
                _S.add((_i, _j, _k))
if _S:
    m.addConstrs((m._x[_i, _j, _k] <= m._d[_k] * m._y[_i, _j] for (_i, _j, _k) in _S), name="sel_strong")
