"""
Library entry tsp_sonnet_allemagne_20261121_181748_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_sonnet_allemagne_20261121_181748_sonnet_agent.lean (same folder). Source: tsp_sonnet_allemagne_20261121_181748_sonnet_agent.

IDEA: Both parents share the same base (two-cycle rows, lifted MTZ rows, depot-linked bounds on u). Parent 1, the stronger one, adds triples on mutual 5-nearest neighbours. Parent 2 contributes a lighter, more selective family of triples and sets on the 4 nearest neighbours. I keep Parent 1's mutual-neighbour triples, its 4-set (city plus 3 nearest) and its sparse 6-set, and I take Parent 2's selective triples (nb0,nb1) and (nb0,nb2) plus its 5-set for every other city. I drop Parent 1's all-pairs triples on the 4 nearest and its shifted 4-set, because they are the most redundant rows. Every set S has |S| ≤ 6 < n for n ≥ 8, so any Hamiltonian tour has at most |S|-1 arcs inside S and every row is valid. The row count stays moderate, which keeps the LPs fast.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, u, n = m._x, m._u, m._n
if n >= 4:
    m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j), name="two_cycle")
    m.addConstrs(
        (u[i] - u[j] + (n - 1) * x[i, j] + (n - 3) * x[j, i] <= n - 2
         for i in range(2, n + 1) for j in range(2, n + 1) if i != j),
        name="lifted_mtz",
    )
    m.addConstrs(
        (u[j] >= 2 + gp.quicksum(x[k, j] for k in range(2, n + 1) if k != j) + (n - 3) * x[j, 1]
         for j in range(2, n + 1)),
        name="lo_depot",
    )
    m.addConstrs(
        (u[j] <= n - gp.quicksum(x[j, k] for k in range(2, n + 1) if k != j) - (n - 3) * x[1, j]
         for j in range(2, n + 1)),
        name="up_depot",
    )
if n >= 8:
    nbs = {}
    for i in range(1, n + 1):
        nbs[i] = sorted((j for j in range(1, n + 1) if j != i),
                        key=lambda j: c[i, j] + c[j, i])[:5]
    sets = set()
    for i in range(1, n + 1):
        nb = nbs[i]
        sets.add(frozenset((i, nb[0], nb[1])))
        sets.add(frozenset((i, nb[0], nb[2])))
        for a, b in itertools.combinations(nb, 2):
            if b in nbs[a] or a in nbs[b]:
                sets.add(frozenset((i, a, b)))
        sets.add(frozenset([i] + nb[:3]))
        if i % 2 == 0:
            sets.add(frozenset([i] + nb[:4]))
        if i % 3 == 0:
            sets.add(frozenset([i] + nb[:5]))
    for S in sets:
        L = list(S)
        m.addConstr(
            gp.quicksum(x[a, b] for a in L for b in L if a != b) <= len(L) - 1
        )
