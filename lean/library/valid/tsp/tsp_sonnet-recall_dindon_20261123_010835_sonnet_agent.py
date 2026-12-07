"""
Library entry tsp_sonnet-recall_dindon_20261123_010835_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_sonnet-recall_dindon_20261123_010835_sonnet_agent.lean (same folder). Source: tsp_sonnet-recall_dindon_20261123_010835_sonnet_agent.

IDEA: This adds the Gavish–Graves single-commodity flow, with auxiliary variables f[i,j] ≥ 0 for the flow on each arc. The depot sends n-1 units into the tour. Every other city consumes exactly one unit, so inflow minus outflow equals 1. Flow can only use selected arcs: f[1,j] ≤ (n-1)·x[1,j] and f[i,j] ≤ (n-2)·x[i,j] for non-depot i and j. No flow returns to the depot, so f[i,1] = 0. In an integer tour, the flow on arc i→j is the number of cities still to visit from j onward, so it is at least 1 when the arc is used, which gives f[i,j] ≥ x[i,j]. The constraints are valid for every tour with n ≥ 3 and never remove an integer solution. Because the flow must reach every city through arcs with capacity proportional to x, the LP cannot place fractional mass on disconnected cycles. The big-M MTZ rows allow exactly that, so this relaxation is known to be stronger than MTZ. I have not tested the size of the gain or the runtime cost of the extra variables.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
if n >= 4:
    _x = m._x
    _arcs = [(i, j) for (i, j) in _x.keys()]
    _f = m.addVars(_arcs, lb=0.0, vtype=GRB.CONTINUOUS, name="gg_f")
    # depot sends n-1 units, nothing returns to depot
    m.addConstr(gp.quicksum(_f[1, j] for j in range(2, n + 1)) == n - 1)
    for i in range(2, n + 1):
        _f[i, 1].UB = 0.0
        m.addConstr(
            gp.quicksum(_f[j, i] for j in range(1, n + 1) if j != i)
            - gp.quicksum(_f[i, j] for j in range(2, n + 1) if j != i)
            == 1
        )
    for (i, j) in _arcs:
        if j == 1:
            continue
        if i == 1:
            m.addConstr(_f[i, j] <= (n - 1) * _x[i, j])
            m.addConstr(_f[i, j] >= _x[i, j])
        else:
            m.addConstr(_f[i, j] <= (n - 2) * _x[i, j])
            m.addConstr(_f[i, j] >= _x[i, j])
