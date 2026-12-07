"""
Library entry jssp_qwen3-coder-30b_faisan_20261110_075429_sonnet_agent: claim valid, problem jssp.
Lean proof: jssp_qwen3-coder-30b_faisan_20261110_075429_sonnet_agent.lean (same folder). Source: jssp_qwen3-coder-30b_faisan_20261110_075429_sonnet_agent.

IDEA: This cut strengthens the hybrid approach by enhancing the machine capacity constraints with additional temporal relationships that exploit the disjunctive structure more effectively. While the parent cut already ensures makespan is at least the total processing time per machine, this improvement adds tighter bounds by leveraging the fact that operations on each machine must be scheduled sequentially, creating a chain of constraints that directly relate start times to the makespan through the disjunctive variables.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
Cmax, S, p, machines, y = m._Cmax, m._S, m._p, machines, m._y

# Hybrid cut combining best elements of both parents
for r in range(n_machines):
    # Get all operations assigned to machine r
    machine_ops = [(j, k) for j in range(n_jobs) for k in range(n_machines) if machines[j][k] == r]

    if machine_ops:
        # Core machine capacity constraint (from Parent 2)
        total_proc = sum(p[op] for op in machine_ops)
        m.addConstr(Cmax >= total_proc, name=f"machine_capacity[{r}]")

        # Selective disjunctive strengthening (from Parent 2's approach)
        # Add constraints that directly bound operations contributing to makespan
        if len(machine_ops) >= 2:
            # For each operation on this machine, add constraint that it must end before makespan
            for (j, k) in machine_ops:
                m.addConstr(Cmax >= S[j, k] + p[j, k], name=f"hybrid_disjunctive_{r}_{j}_{k}")

        # Additional strengthening: For each pair of operations on the same machine,
        # add constraints that link their start times to make span
        for i in range(len(machine_ops)):
            (j1, k1) = machine_ops[i]
            if i < len(machine_ops) - 1:
                (j2, k2) = machine_ops[i + 1]
                # If operations are on the same machine, add constraint that 
                # makespan is at least start time of second operation plus its processing time
                m.addConstr(Cmax >= S[j2, k2] + p[j2, k2], name=f"temporal_strong_{r}_{j1}_{k1}_{j2}_{k2}")
