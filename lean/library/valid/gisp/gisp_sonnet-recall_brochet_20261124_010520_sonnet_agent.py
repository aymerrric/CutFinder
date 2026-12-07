"""
Library entry gisp_sonnet-recall_brochet_20261124_010520_sonnet_agent: claim valid, problem gisp.
Lean proof: gisp_sonnet-recall_brochet_20261124_010520_sonnet_agent.lean (same folder). Source: gisp_sonnet-recall_brochet_20261124_010520_sonnet_agent.

IDEA: These are wheel inequalities on the permanent-edge graph. Take a hub h and five of its permanent neighbours that contain a permanent 5-cycle (chords are allowed). Then 2·x[h] + sum of the rim x <= 2. If h is chosen, no rim node can be chosen, because they are all permanent neighbours of h, so the left side is 2. If h is not chosen, the rim contains a permanent 5-cycle, so at most 2 rim nodes can be chosen, and the left side is at most 2. At the LP point x = 1/2 the left side is 1 + 2.5 = 3.5, so the point is cut off. The rows contain no y variables, so they hold whatever removable edges are removed. They also cut off LP vertices that satisfy the plain 5-hole and clique rows. The build uses a per-hub step budget, a per-hub cap and a global cap, so it is fast and the model stays light.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
padj = {v: set() for v in m._nodes}
for (i, j) in m._permanent:
    padj[i].add(j)
    padj[j].add(i)
seen = set()
wheels = []
GLOBAL_CAP = 600
PER_HUB = 4
BUDGET = 3000
for h in sorted(m._nodes):
    if len(wheels) >= GLOBAL_CAP:
        break
    N = padj[h]
    if len(N) < 5:
        continue
    nb = {v: padj[v] & N for v in N}
    found = []
    steps = [0]
    for s in sorted(N):
        if len(found) >= PER_HUB or steps[0] > BUDGET:
            break
        path = [s]

        def dfs():
            if len(found) >= PER_HUB or steps[0] > BUDGET:
                return
            last = path[-1]
            for v in sorted(nb[last]):
                if v <= s or v in path:
                    continue
                steps[0] += 1
                if steps[0] > BUDGET or len(found) >= PER_HUB:
                    return
                if len(path) == 4:
                    if s in nb[v]:
                        found.append(path + [v])
                    continue
                path.append(v)
                dfs()
                path.pop()

        dfs()
    for cyc in found:
        key = (h, frozenset(cyc))
        if key in seen:
            continue
        seen.add(key)
        wheels.append((h, cyc))

for k, (h, cyc) in enumerate(wheels):
    m.addConstr(2 * x[h] + gp.quicksum(x[v] for v in cyc) <= 2, name=f"pwheel5_{k}")
