"""
Library entry imo6_qwen3-coder-30b_anguille_20261123_200450_sonnet_agent: claim valid, problem imo6.
Lean proof: imo6_qwen3-coder-30b_anguille_20261123_200450_sonnet_agent.lean (same folder). Source: imo6_qwen3-coder-30b_anguille_20261123_200450_sonnet_agent.

IDEA: This cut is based on the fundamental property that each row must have exactly one hole and each column must have exactly one hole. Since every tile that covers a cell in a row must start somewhere in that row, and we know that each row has exactly one hole, we can create a constraint that relates the number of tile starts to the number of holes in each row. Specifically, for any valid solution, if we consider the holes in each row, there must be at least one tile start per row (since each row needs to be covered by tiles except for its hole). This constraint is valid because even when holes are positioned optimally, every row still requires at least one tile to cover it.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, s, h, N, I = m._x, m._s, m._h, m._N, m._I
# Valid cut: each row needs at least one tile start to cover its hole
# This is always true because every feasible solution must have exactly one hole per row
m.addConstr(gp.quicksum(s[a, b, i] for (a, b) in I for i in range(1, N + 1)) >= N, name="row_hole_tile_relation")
