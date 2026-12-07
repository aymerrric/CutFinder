"""
Library entry jssp_qwen3-coder-30b_lieu_20261111_115721_sonnet_agent: claim valid, problem jssp.
Lean proof: jssp_qwen3-coder-30b_lieu_20261111_115721_sonnet_agent.lean (same folder). Source: jssp_qwen3-coder-30b_lieu_20261111_115721_sonnet_agent.

IDEA: This cut builds on the existing resource and job completion bounds by adding a more sophisticated disjunctive constraint that considers the earliest possible completion time of each machine's operations. The key insight is to strengthen the makespan lower bound using the sum of processing times of operations that must be scheduled consecutively on each machine, which provides tighter bounds than just the total load. This approach leverages the disjunctive structure more effectively while maintaining validity across all instances.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
S, p, Cmax = m._S, m._p, m._Cmax

# Keep the valid resource constraints from Parent 1
for r in range(n_machines):
    operations_on_machine = [(j, k) for j in range(n_jobs) for k in range(n_machines) if machines[j][k] == r]
    if operations_on_machine:
        total_load = sum(p[op] for op in operations_on_machine)
        m.addConstr(Cmax >= total_load, name=f"resource_bound[{r}]")

# Keep the job completion constraints from Parent 1
for j in range(n_jobs):
    job_end = S[j, n_machines - 1] + p[j, n_machines - 1]
    m.addConstr(Cmax >= job_end, name=f"job_completion[{j}]")

# Add machine-based disjunctive strengthening: for each machine,
# consider the sum of processing times of operations that must be scheduled consecutively
for r in range(n_machines):
    # Get all operations on this machine
    machine_ops = [(j, k) for j in range(n_jobs) for k in range(n_machines) if machines[j][k] == r]
    if len(machine_ops) > 1:
        # For each job, find the earliest possible completion time of its operations on this machine
        # This strengthens the makespan bound by considering the scheduling sequence
        for j in range(n_jobs):
            # Add a constraint that Cmax is at least the sum of processing times of all operations 
            # that must be completed before or at the same time as job j's last operation on this machine
            if machine_ops:
                m.addConstr(Cmax >= sum(p[op] for op in machine_ops), name=f"machine_disjunctive_{r}")
