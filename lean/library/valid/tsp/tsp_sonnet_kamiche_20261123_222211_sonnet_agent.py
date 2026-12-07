"""
Library entry tsp_sonnet_kamiche_20261123_222211_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_sonnet_kamiche_20261123_222211_sonnet_agent.lean (same folder). Source: tsp_sonnet_kamiche_20261123_222211_sonnet_agent.

IDEA: I keep the parent's structure (nearest-neighbour SECs, lifted two-cycle MTZ rows on mutual-near pairs, depot bounds on u) and add two light families. The first is the window (i, nb0, nb2, nb3), a local SEC like the existing ones. The second is the 2-cycle elimination x[p,q] + x[q,p] <= 1 on the mutual-near pairs. It is the |S|=2 case of the SEC and holds because a tour with n >= 3 never uses both directions of an arc pair. The parent's lifted rows only imply it weakly, and for a near pair this is the most likely fractional pattern in the LP relaxation. It adds only one row per near pair, so the model stays light. Every SEC is valid because a tour has at most |S|-1 arcs inside a proper subset S. The lifted and depot rows are valid by the parent's case analysis.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, u, n = m._x, m._u, m._n
cities = list(range(1, n + 1))
if n >= 8:
    seen = set()

    def add_sec(S):
        fs = frozenset(S)
        if fs in seen or len(fs) >= n or len(fs) < 3:
            return
        seen.add(fs)
        l = sorted(fs)
        m.addConstr(
            gp.quicksum(x[p, q] for p in l for q in l if p != q) <= len(l) - 1,
            name="xsec_" + "_".join(str(t) for t in l),
        )

    nbs = {}
    for i in cities:
        nbs[i] = sorted((j for j in cities if j != i), key=lambda j: c[i, j] + c[j, i])[:5]

    for i in cities:
        nb = nbs[i]
        add_sec((i, nb[0], nb[1]))
        add_sec((i, nb[0], nb[2]))
        add_sec((i, nb[1], nb[2]))
        add_sec((i, nb[0], nb[1], nb[2]))
        add_sec((i, nb[0], nb[1], nb[2], nb[3]))
        add_sec((i, nb[0], nb[1], nb[2], nb[3], nb[4]))
        add_sec((i, nb[1], nb[2], nb[3]))
        add_sec((i, nb[0], nb[1], nb[3]))
        add_sec((i, nb[0], nb[2], nb[3]))
        a = nb[0]
        b = nbs[a][0]
        add_sec((i, a, b))
        add_sec((i, a, b, nbs[a][1]))

    pairs = set()
    for i in cities:
        nb = nbs[i]
        pairs.add(frozenset((i, nb[0])))
        for j in nb[1:3]:
            if i in nbs[j][:3]:
                pairs.add(frozenset((i, j)))

    for P in pairs:
        if len(P) != 2:
            continue
        p, q = tuple(P)
        m.addConstr(x[p, q] + x[q, p] <= 1, name="x2c_%d_%d" % (p, q))
        if p != 1 and q != 1:
            m.addConstr(u[p] - u[q] + (n - 1) * x[p, q] + (n - 3) * x[q, p] <= n - 2,
                        name="xdl_%d_%d" % (p, q))
            m.addConstr(u[q] - u[p] + (n - 1) * x[q, p] + (n - 3) * x[p, q] <= n - 2,
                        name="xdl_%d_%d" % (q, p))

    m.addConstrs(
        (u[j] >= 3 - x[1, j] + (n - 3) * x[j, 1] for j in range(2, n + 1)),
        name="xdepot_lb",
    )
    m.addConstrs(
        (u[j] <= n - 1 - (n - 3) * x[1, j] + x[j, 1] for j in range(2, n + 1)),
        name="xdepot_ub",
    )
