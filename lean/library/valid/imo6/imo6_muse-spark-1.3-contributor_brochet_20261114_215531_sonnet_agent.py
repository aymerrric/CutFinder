"""
Library entry imo6_muse-spark-1.3-contributor_brochet_20261114_215531_sonnet_agent: claim valid, problem imo6.
Lean proof: imo6_muse-spark-1.3-contributor_brochet_20261114_215531_sonnet_agent.lean (same folder). Source: imo6_muse-spark-1.3-contributor_brochet_20261114_215531_sonnet_agent.

IDEA: Both parents use the hole-distinctness cap sum_i x[a,b,i]<=N-w, Parent1 for all strips and Parent2 only for the widest w>=N-2, while Parent2 adds tiles>=N from a neighbour-hole argument. A tile covering (i,p) where p is the hole of row i-1 is inactive in row i-1 so must start in i, and similarly covering (i,r) with r the hole of row i+1 must end in i, so for N>=2 every row contains at least one start and one end; this implies tiles>=N and is strictly stronger per-row. Keeping this strengthened row start/end form plus the wide-strip caps extended to w>=N-4 retains the common valid cap where it is strongest (small RHS forces strip diversity and cuts fractional spreading of x) and the global bound lift, while dropping Parent1's redundant Xs<=H*Ss and weak small-w caps to stay light with O(N) constraints.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
N, I = m._N, m._I
s, x, t = m._s, m._x, m._t
if N >= 2:
    for i in range(1, N + 1):
        m.addConstr(gp.quicksum(s[a, b, i] for (a, b) in I) >= 1, name=f"row_start_{i}")
        m.addConstr(gp.quicksum(t[a, b, i] for (a, b) in I) >= 1, name=f"row_end_{i}")
thr = N - 4
for (a, b) in I:
    w = b - a + 1
    if w >= thr:
        m.addConstr(gp.quicksum(x[a, b, i] for i in range(1, N + 1)) <= N - w, name=f"widecap_{a}_{b}")
