"""
Library entry imo6_qwen3-coder-30b-recall_baudroie_20261123_201637_sonnet_agent: claim valid, problem imo6.
Lean proof: imo6_qwen3-coder-30b-recall_baudroie_20261123_201637_sonnet_agent.lean (same folder). Source: imo6_qwen3-coder-30b-recall_baudroie_20261123_201637_sonnet_agent.

IDEA: This cut comes from the fundamental observation that in any valid solution, we must have at least N tiles - one for each row (or equivalently each column) since each row has exactly one uncovered cell (hole), and these holes cannot be covered by the same tile. The constraint ensures that the number of tile starts is at least N, which is a valid lower bound on the optimal solution value.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
m.addConstr(m._s.sum() >= m._N)
