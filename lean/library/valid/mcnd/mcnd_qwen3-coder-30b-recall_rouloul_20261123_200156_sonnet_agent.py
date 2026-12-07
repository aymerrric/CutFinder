"""
Library entry mcnd_qwen3-coder-30b-recall_rouloul_20261123_200156_sonnet_agent: claim valid, problem mcnd.
Lean proof: mcnd_qwen3-coder-30b-recall_rouloul_20261123_200156_sonnet_agent.lean (same folder). Source: mcnd_qwen3-coder-30b-recall_rouloul_20261123_200156_sonnet_agent.

IDEA: Enough open arcs out of every origin: the flow leaving node s is at least the total demand of the commodities that start at s, and only open arcs carry flow, so at least q_s arcs leaving s are open, q_s being the smallest q whose q largest capacities out of s sum to that supply: sum_j y[s, j] >= q_s. Valid for every feasible solution; the LP opens fractions of arcs, which this integer count forbids.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
y, u, d, O = m._y, m._u, m._d, m._O
for s in set(O.values()):
    supply = sum(d[k] for k in m._K if O[k] == s)
    caps = sorted((u[i, j] for (i, j) in m._A if i == s), reverse=True)
    q = next((n for n in range(1, len(caps) + 1) if sum(caps[:n]) >= supply), len(caps))
    m.addConstr(gp.quicksum(y[i, j] for (i, j) in m._A if i == s) >= q, name=f"origin_arcs[{s}]")
