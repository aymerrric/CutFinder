"""
Library entry jssp_qwen3-coder-30b_jabiru_20261123_020938_sonnet_agent: claim valid, problem jssp.
Lean proof: jssp_qwen3-coder-30b_jabiru_20261123_020938_sonnet_agent.lean (same folder). Source: jssp_qwen3-coder-30b_jabiru_20261123_020938_sonnet_agent.

IDEA: This hybrid cut combines the machine utilization bounds from Parent 1 with the selective sequence constraints from Parent 2, but introduces a refinement that leverages the temporal separation logic. It maintains the fundamental insight that makespan must be at least the total processing time on each machine, while adding carefully chosen sequencing relationships that help Gurobi better understand the disjunctive structure without over-constraining the model. The cut uses a threshold-based approach to determine when sequence constraints are beneficial, creating a more adaptive and efficient constraint system.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
S, Cmax, y, p, big_m = m._S, m._Cmax, m._y, m._p, m._bigM

# Hybrid approach: machine utilization with selective temporal separation
for r in range(n_machines):
    ops_on_machine = [(j, k) for j in range(n_jobs) for k in range(n_machines) if machines[j][k] == r]

    if ops_on_machine:
        # Basic machine utilization constraint (from Parent 1)
        total_processing = sum(p[j, k] for (j, k) in ops_on_machine)
        m.addConstr(Cmax >= total_processing, name=f"machine_utilization[{r}]")

        # Selective sequence constraints with threshold (from Parent 2)
        if len(ops_on_machine) >= 2:
            # Only add constraints when there are enough operations to make it meaningful
            for i, (j1, k1) in enumerate(ops_on_machine):
                for j2, k2 in ops_on_machine[i+1:]:
                    if j1 != j2 and machines[j1][k1] == r and machines[j2][k2] == r:
                        # Add temporal separation constraints with a condition
                        # Only add when the operations have significant processing times
                        if p[j1, k1] > 5 or p[j2, k2] > 5:
                            m.addConstr(S[j2, k2] >= S[j1, k1] + p[j1, k1] - big_m * (1 - y[j1, k1, j2, k2]))
                            m.addConstr(S[j1, k1] >= S[j2, k2] + p[j2, k2] - big_m * y[j1, k1, j2, k2])
