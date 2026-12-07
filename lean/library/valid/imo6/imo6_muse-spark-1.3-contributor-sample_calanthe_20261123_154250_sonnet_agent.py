"""
Library entry imo6_muse-spark-1.3-contributor-sample_calanthe_20261123_154250_sonnet_agent: claim valid, problem imo6.
Lean proof: imo6_muse-spark-1.3-contributor-sample_calanthe_20261123_154250_sonnet_agent.lean (same folder). Source: imo6_muse-spark-1.3-contributor-sample_calanthe_20261123_154250_sonnet_agent.

IDEA: Any feasible tiling has at least one start in every row, so at least N tiles, but N is impossible for N>2: with exactly one start per row the first row is a single width N-1 strip missing only its edge hole, hence it contains the second row's hole in a different column and cannot continue, so the second row also starts its single strip, and by induction every tile is 1x(N-1) and every hole is on the edge, impossible with N distinct columns and only two edge columns. Thus every feasible solution has at least N+1 tiles, which is tight, and a single global constraint lifts the root LP from below 1 to N+1 with negligible overhead.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
if m._N > 2:
    m.addConstr(m._s.sum() >= m._N + 1, name="tiles_Nplus1")
