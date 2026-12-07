"""
Library entry imo6_muse-spark-1.3-contributor-recall_encyclia_20261123_154300_sonnet_agent: claim valid, problem imo6.
Lean proof: imo6_muse-spark-1.3-contributor-recall_encyclia_20261123_154300_sonnet_agent.lean (same folder). Source: imo6_muse-spark-1.3-contributor-recall_encyclia_20261123_154300_sonnet_agent.

IDEA: If the tiling uses K tiles there is at least one start and one end in every row, so K=N forces exactly one start and one end per row. Summing the flow over all strips gives A(i)-A(i-1)=S(i)-E(i-1) where A is the number of active strips, so A(i)=1 for all rows. One active strip can cover a row only if the hole is at an end, so all N holes would be in columns 1 or N, impossible for N>=3 since columns 2..N-1 must appear and holes are a permutation. Hence K>=N+1 for N>=3, i.e. one knapsack row on the starts lifts the LP from ~1 to N+1.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
if m._N >= 3:
    m.addConstr(m._s.sum() >= m._N + 1)
