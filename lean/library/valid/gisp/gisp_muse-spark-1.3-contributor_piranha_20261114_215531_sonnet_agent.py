"""
Library entry gisp_muse-spark-1.3-contributor_piranha_20261114_215531_sonnet_agent: claim valid, problem gisp.
Lean proof: gisp_muse-spark-1.3-contributor_piranha_20261114_215531_sonnet_agent.lean (same folder). Source: gisp_muse-spark-1.3-contributor_piranha_20261114_215531_sonnet_agent.

IDEA: Permanent edges alone imply the stable-set polytope, so any odd closed walk in the permanent graph yields a Chvatal-Gomory cut. Summing x[u]+x[v]<=1 around a 5-cycle i-j-a-b-k-i gives 2*(x[i]+x[j]+x[a]+x[b]+x[k])<=5, and integrality rounds 2.5 down to 2. We add chordless 5-holes sum<=2: valid for every integer feasible point by that rounding, violated by 0.5 at the typical LP point x~0.5, pure x-only so it cannot be evaded by raising cheap y, forcing x down and lifting the dual bound. It uses only parity/rounding on cycles, unlike clique packing, star-matching or universal lifting.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
adj = {v: set() for v in m._nodes}
for u, v in m._permanent:
    adj[u].add(v)
    adj[v].add(u)
neigh = {}
for v in m._nodes:
    lst = list(adj[v])
    if len(lst) > 12:
        lst = lst[:12]
    neigh[v] = lst
seen = set()
cnt = 0
limit = len(m._nodes)
for i in m._nodes:
    if cnt >= limit:
        break
    Ni = neigh[i]
    if len(Ni) < 2:
        continue
    found = False
    for j in Ni:
        if found:
            break
        for a in neigh[j]:
            if a == i:
                continue
            if a in adj[i]:
                continue
            if found:
                break
            for b in neigh[a]:
                if b == i or b == j or b == a:
                    continue
                if b in adj[j]:
                    continue
                if b in adj[i]:
                    continue
                if found:
                    break
                for k in Ni:
                    if k == j or k == a or k == b:
                        continue
                    if k not in adj[b]:
                        continue
                    if k in adj[j]:
                        continue
                    if k in adj[a]:
                        continue
                    key = frozenset((i, j, a, b, k))
                    if key in seen:
                        continue
                    seen.add(key)
                    m.addConstr(x[i] + x[j] + x[a] + x[b] + x[k] <= 2, name=f"perm_odd5hole_{cnt}")
                    cnt += 1
                    found = True
                    break
