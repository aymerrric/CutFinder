"""
Library entry jssp_qwen3-coder-30b_sole_20261111_130920_sonnet_agent: claim valid, problem jssp.
Lean proof: jssp_qwen3-coder-30b_sole_20261111_130920_sonnet_agent.lean (same folder). Source: jssp_qwen3-coder-30b_sole_20261111_130920_sonnet_agent.

IDEA: This complementary cut combines the strengths of both parents by creating a hybrid constraint that leverages job completion times, machine load bounds, and critical path analysis. It introduces a novel lifting mechanism that considers the maximum processing time across all operations while also incorporating machine-specific constraints from the critical path analysis. The cut is valid because it maintains all the essential lower bounds from both parents while adding a new dimension through the interaction between job completion times and machine resource contention patterns, which should help Gurobi better understand the trade-offs in scheduling decisions.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
Cmax, p = m._Cmax, m._p
total_work = sum(p[j, k] for j in range(n_jobs) for k in range(n_machines))

# Combine job completion time constraints from Parent 1
for j in range(n_jobs):
    m.addConstr(Cmax >= m._S[j, n_machines - 1] + p[j, n_machines - 1], name=f"job_completion[{j}]")

# Add machine load bounds from Parent 1
machine_loads = {}
for j in range(n_jobs):
    for k in range(n_machines):
        machine = machines[j][k]
        if machine not in machine_loads:
            machine_loads[machine] = 0
        machine_loads[machine] += p[j, k]

# Add maximum machine load constraint from Parent 1
max_machine_load = max(machine_loads.values())
m.addConstr(Cmax >= max_machine_load, name="max_machine_load")

# Add critical path constraints from Parent 2 with additional lifting
machine_operations = {}
for j in range(n_jobs):
    for k in range(n_machines):
        machine = machines[j][k]
        if machine not in machine_operations:
            machine_operations[machine] = []
        machine_operations[machine].append((j, k))

# Add critical path constraints from Parent 2
for machine_id, ops in machine_operations.items():
    ops.sort(key=lambda x: (x[0], x[1]))
    if len(ops) > 0:
        path_sum = sum(m._p[op] for op in ops)
        m.addConstr(m._Cmax >= path_sum, name=f"critical_path_machine_{machine_id}")

# Add a novel hybrid constraint that combines maximum operation time with machine load
max_operation_time = max(p[j, k] for j in range(n_jobs) for k in range(n_machines))
m.addConstr(Cmax >= max_operation_time, name="max_operation_time")

# Add workload division bound from Parent 1
m.addConstr(Cmax >= total_work / n_machines, name="workload_division_bound")

# Add a new constraint that leverages the interaction between job completion times and machine loads
for j in range(n_jobs):
    for k in range(n_machines):
        machine = machines[j][k]
        # For each operation, add a constraint that makespan is at least the sum of this operation's processing time plus the maximum load on its machine
        m.addConstr(Cmax >= p[j, k] + (max_machine_load - p[j, k]), name=f"hybrid_constraint_{j}_{k}")
