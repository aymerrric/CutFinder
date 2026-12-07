"""
Library entry jssp_muse-spark-1.3-contributor-recall_kamiche_20261123_154250_sonnet_agent: claim valid, problem jssp.
Lean proof: jssp_muse-spark-1.3-contributor-recall_kamiche_20261123_154250_sonnet_agent.lean (same folder). Source: jssp_muse-spark-1.3-contributor-recall_kamiche_20261123_154250_sonnet_agent.

IDEA: The single-machine relaxation with heads and tails. For operation (j,k) let head r=sum_{t<k}p and tail q=sum_{t>k}p, so S>=r and Cmax>=S+p+q in any feasible schedule. On a fixed machine, for any subset S of its operations let r_min=min_S r and q_min=min_S q; sequencing them without overlap from >=r_min gives last completion on the machine >=r_min+sum_S p, and the job of that last operation still needs its tail, so Cmax>=r_min+sum_S p+q_min. This is the textbook Carlier/Jackson 1|r_j,q_j|Cmax bound. Taking the maximum over O(n^2) threshold sets {i:r_i>=R,q_i>=Q} gives a constant bottleneck bound B_m per machine with one row Cmax>=B_m, dominating the whole-machine load bound and raising the root lower bound with negligible overhead.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
Cmax = m._Cmax
for mm in range(n_machines):
    ops = [(j, k) for j in range(n_jobs) for k in range(n_machines) if machines[j][k] == mm]
    if not ops:
        continue
    r = {(j, k): sum(times[j][:k]) for (j, k) in ops}
    q = {(j, k): sum(times[j][k+1:]) for (j, k) in ops}
    p = {(j, k): times[j][k] for (j, k) in ops}
    r_vals = [r[o] for o in ops]
    q_vals = [q[o] for o in ops]
    best = 0
    for rv in r_vals:
        for qv in q_vals:
            s = 0
            for o in ops:
                if r[o] >= rv and q[o] >= qv:
                    s += p[o]
            if s > 0:
                cand = rv + s + qv
                if cand > best:
                    best = cand
    m.addConstr(Cmax >= best, name=f"machine_subset_lb_{mm}")
