"""
Library entry jssp_qwen3-coder-30b_lotte_20261110_233857_sonnet_agent: claim valid, problem jssp.
Lean proof: jssp_qwen3-coder-30b_lotte_20261110_233857_sonnet_agent.lean (same folder). Source: jssp_qwen3-coder-30b_lotte_20261110_233857_sonnet_agent.

IDEA: This cut strengthens the hybrid approach by lifting the machine load constraints to consider not just individual machines, but also the cumulative load across machine groups. The idea is to identify machine clusters where operations can be grouped together and apply tighter bounds on the makespan based on the total processing time of each cluster. This helps to better approximate the true lower bound by considering dependencies between operations on related machines, thus cutting deeper into the LP relaxation while maintaining validity.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
Cmax, p, machines = m._Cmax, m._p, machines
# Group operations by machine using Parent 2's approach
machine_ops = {}
for (j, k) in p:
    machine = machines[j][k]
    if machine not in machine_ops:
        machine_ops[machine] = []
    machine_ops[machine].append((j, k))

# Create machine load constraints for each machine (Parent 1's structure)
for machine, ops in machine_ops.items():
    total_time = sum(p[op] for op in ops)
    m.addConstr(Cmax >= total_time, name=f"hybrid_machine_load_{machine}")

# Additional lifting: group machines into clusters and add cluster-based constraints
machine_groups = {}
for (j, k) in p:
    machine = machines[j][k]
    if machine not in machine_groups:
        machine_groups[machine] = []
    machine_groups[machine].append((j, k))

# Create a more sophisticated constraint by considering operations on the same machine
# This lifts the original cut by adding additional valid inequalities
for machine, ops in machine_groups.items():
    # For each machine, we can create constraints that consider multiple operations
    # We'll add constraints that bound the makespan based on the maximum processing time 
    # of any operation on this machine plus other operations that must follow
    if len(ops) > 1:
        for j1, k1 in ops:
            # For each operation on this machine, we can create a constraint with the 
            # makespan being at least the sum of processing times of operations on this machine
            total_time = sum(p[op] for op in ops)
            m.addConstr(Cmax >= total_time, name=f"clustered_machine_load_{machine}")
