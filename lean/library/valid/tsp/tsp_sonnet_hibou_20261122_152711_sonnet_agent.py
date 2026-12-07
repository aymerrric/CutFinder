"""
Library entry tsp_sonnet_hibou_20261122_152711_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_sonnet_hibou_20261122_152711_sonnet_agent.lean (same folder). Source: tsp_sonnet_hibou_20261122_152711_sonnet_agent.

IDEA: Keep the parent's rows (2-cycle, triple, quad, 5-set, 6-set and 7-set subtour rows on nearest-neighbour clusters, lifted MTZ rows on neighbour pairs, depot bounds, and the sum of u). Add one more sparse family: an 8-city subtour row x(S) <= 7 for each city and its 7 nearest neighbours, guarded by n >= 9. This adds n rows. The rows are valid because a Hamiltonian cycle has at most |S|-1 arcs inside any proper subset S. They cut off fractional solutions made of several small cycles in dense local regions, which should raise the lower bound at a small LP cost.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, u, n = m._x, m._u, m._n
if n >= 7:
    pairs2 = set()
    triples = set()
    quads = set()
    quints = set()
    sexts = set()
    septs = set()
    octs = set()
    for i in range(1, n + 1):
        nb = sorted((j for j in range(1, n + 1) if j != i),
                    key=lambda j: c[i, j] + c[j, i])
        for j in nb[:6]:
            pairs2.add((min(i, j), max(i, j)))
        n4 = nb[:4]
        for a in range(4):
            for b in range(a + 1, 4):
                triples.add(tuple(sorted((i, n4[a], n4[b]))))
        quads.add(tuple(sorted((i, nb[0], nb[1], nb[2]))))
        quads.add(tuple(sorted((i, nb[0], nb[1], nb[3]))))
        quints.add(tuple(sorted((i, nb[0], nb[1], nb[2], nb[3]))))
        sexts.add(tuple(sorted((i, nb[0], nb[1], nb[2], nb[3], nb[4]))))
        if n >= 8:
            septs.add(tuple(sorted((i, nb[0], nb[1], nb[2], nb[3], nb[4], nb[5]))))
        if n >= 9:
            octs.add(tuple(sorted((i, nb[0], nb[1], nb[2], nb[3], nb[4], nb[5], nb[6]))))
    for (a, b) in pairs2:
        m.addConstr(x[a, b] + x[b, a] <= 1)
    for S in triples:
        m.addConstr(gp.quicksum(x[a, b] for a in S for b in S if a != b) <= 2)
    for S in quads:
        m.addConstr(gp.quicksum(x[a, b] for a in S for b in S if a != b) <= 3)
    for S in quints:
        m.addConstr(gp.quicksum(x[a, b] for a in S for b in S if a != b) <= 4)
    for S in sexts:
        m.addConstr(gp.quicksum(x[a, b] for a in S for b in S if a != b) <= 5)
    for S in septs:
        m.addConstr(gp.quicksum(x[a, b] for a in S for b in S if a != b) <= 6)
    for S in octs:
        m.addConstr(gp.quicksum(x[a, b] for a in S for b in S if a != b) <= 7)
    lp = set()
    for i in range(2, n + 1):
        nb = sorted((j for j in range(2, n + 1) if j != i),
                    key=lambda j: c[i, j] + c[j, i])[:4]
        for j in nb:
            lp.add((i, j))
            lp.add((j, i))
    for (i, j) in lp:
        m.addConstr(u[i] - u[j] + (n - 1) * x[i, j] + (n - 3) * x[j, i] <= n - 2)
    for j in range(2, n + 1):
        m.addConstr(u[j] >= 3 - x[1, j] + (n - 3) * x[j, 1])
        m.addConstr(u[j] <= n - 1 + x[j, 1] - (n - 3) * x[1, j])
    m.addConstr(gp.quicksum(u[i] for i in range(1, n + 1)) == n * (n + 1) // 2)
