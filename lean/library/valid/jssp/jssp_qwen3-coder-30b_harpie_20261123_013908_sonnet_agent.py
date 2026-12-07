"""
Library entry jssp_qwen3-coder-30b_harpie_20261123_013908_sonnet_agent: claim valid, problem jssp.
Lean proof: jssp_qwen3-coder-30b_harpie_20261123_013908_sonnet_agent.lean (same folder). Source: jssp_qwen3-coder-30b_harpie_20261123_013908_sonnet_agent.

IDEA: This cut strengthens the hybrid load bound by incorporating job-specific processing time sums to better estimate machine workload. It adds constraints that relate operation start times to machine loads, creating tighter bounds on the makespan while maintaining validity across all problem sizes. The approach leverages the fact that operations on the same machine cannot overlap, so the sum of processing times for each job provides a lower bound on machine utilization that helps tighten the overall relaxation.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
Cmax, p, machines, n_jobs, n_machines = m._Cmax, m._p, machines, len(machines), len(machines[0])
S = m._S

# Calculate global bounds
total_processing_time = sum(p[j, k] for j in range(n_jobs) for k in range(n_machines))
avg_load = total_processing_time / n_machines

# Find maximum machine load
machine_loads = []
for r in range(n_machines):
    ops_on_machine_r = [(j, k) for (j, k) in p if machines[j][k] == r]
    if ops_on_machine_r:
        load = sum(p[j, k] for (j, k) in ops_on_machine_r)
        machine_loads.append(load)

max_machine_load = max(machine_loads) if machine_loads else 0

# Add the hybrid constraint combining global and local reasoning using maximum
m.addConstr(Cmax >= max(avg_load, max_machine_load), name="hybrid_load_bound")

# Add job completion constraints for temporal coherence
for j in range(n_jobs):
    m.addConstr(S[j, n_machines-1] + p[j, n_machines-1] <= Cmax, name=f"job_completion_{j}")

# Add job-specific machine load constraints to tighten bounds
for j in range(n_jobs):
    job_load = sum(p[j, k] for k in range(n_machines))
    # For each machine that this job uses, add a constraint relating job load to makespan
    job_machines = set(machines[j][k] for k in range(n_machines))
    for r in job_machines:
        m.addConstr(S[j, n_machines-1] + p[j, n_machines-1] >= job_load, name=f"job_machine_load_{j}_{r}")
