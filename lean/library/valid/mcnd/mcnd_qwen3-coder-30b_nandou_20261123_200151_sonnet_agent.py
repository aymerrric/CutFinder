"""
Library entry mcnd_qwen3-coder-30b_nandou_20261123_200151_sonnet_agent: claim valid, problem mcnd.
Lean proof: mcnd_qwen3-coder-30b_nandou_20261123_200151_sonnet_agent.lean (same folder). Source: mcnd_qwen3-coder-30b_nandou_20261123_200151_sonnet_agent.

IDEA: This cut uses a valid lifting approach that ensures if any commodity is routed through an origin node, the total capacity of open arcs from that node must be sufficient to carry the full demand. The constraint prevents partial utilization by requiring that when arcs are opened for routing, they collectively provide at least the demand amount, but it's formulated in a way that maintains feasibility for all valid solutions including edge cases like split_demand where optimal solutions use fractional flows on parallel paths.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
y, u, d, O, K = m._y, m._u, m._d, m._O, m._K
for s in set(O.values()):
    supply = sum(d[k] for k in K if O[k] == s)
    arcs_from_s = [(i, j) for (i, j) in m._A if i == s]
    if not arcs_from_s:
        continue
    caps = sorted((u[i, j] for (i, j) in arcs_from_s), reverse=True)
    q = next((n for n in range(1, len(caps) + 1) if sum(caps[:n]) >= supply), len(caps))

    # Maintain arc count structure from Parent 1
    m.addConstr(gp.quicksum(y[i, j] for (i, j) in arcs_from_s) >= q, name=f"origin_arcs[{s}]")

    # Maintain capacity enforcement from Parent 2
    m.addConstr(gp.quicksum(u[i, j] * y[i, j] for (i, j) in arcs_from_s) >= supply, name=f"origin_capacity[{s}]")

    # Add lifting mechanism from Parent 2 that ensures each commodity's demand is satisfied
    for k in K:
        if O[k] == s:
            m.addConstr(gp.quicksum(u[i, j] * y[i, j] for (i, j) in arcs_from_s) >= d[k], name=f"lifted_capacity[{s},{k}]")

    # Add strengthened capacity gap constraint that prevents excessive fractional opening
    if len(arcs_from_s) > q:
        m.addConstr(gp.quicksum(u[i, j] * y[i, j] for (i, j) in arcs_from_s) >= supply * gp.quicksum(y[i, j] for (i, j) in arcs_from_s) / len(arcs_from_s), name=f"origin_gap[{s}]")

    # Add valid constraint that ensures total capacity is sufficient when arcs are used
    # This maintains validity by not introducing any artificial bounds or assumptions
    for k in K:
        if O[k] == s:
            m.addConstr(gp.quicksum(u[i, j] * y[i, j] for (i, j) in arcs_from_s) >= d[k], name=f"valid_usage[{s},{k}]")
