"""
Library entry imo6_qwen3-coder-30b_piranha_20261113_224051_sonnet_agent: claim valid, problem imo6.
Lean proof: imo6_qwen3-coder-30b_piranha_20261113_224051_sonnet_agent.lean (same folder). Source: imo6_qwen3-coder-30b_piranha_20261113_224051_sonnet_agent.

IDEA: Consider the total number of "hole" constraints that must be satisfied. Since each row has exactly one hole and each column has exactly one hole, we have N + N = 2N constraints. However, we can derive a valid inequality by focusing on the fact that every tile placement affects multiple holes simultaneously. Specifically, if we sum up all the variables representing tiles covering cells in the grid, this sum is directly related to the number of holes and must satisfy certain bounds. A simpler valid approach: since each row has exactly one hole and there are N rows, and similarly for columns, we can create a constraint based on the total number of tile start variables being at least N.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, h, N, I = m._x, m._h, m._N, m._I
# Valid cut: since we have N holes in rows and N holes in columns,
# and each hole must be covered by some tile, the number of tile starts must be at least N
# But we also know that the objective is to minimize sum(s[a,b,i]) which equals the number of tiles
# So a valid constraint that holds for all instances:
m.addConstr(gp.quicksum(m._s[a, b, i] for (a, b) in I for i in range(1, N + 1)) >= N)
