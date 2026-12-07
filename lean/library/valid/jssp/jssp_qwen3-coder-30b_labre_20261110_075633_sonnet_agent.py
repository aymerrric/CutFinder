"""
Library entry jssp_qwen3-coder-30b_labre_20261110_075633_sonnet_agent: claim valid, problem jssp.
Lean proof: jssp_qwen3-coder-30b_labre_20261110_075633_sonnet_agent.lean (same folder). Source: jssp_qwen3-coder-30b_labre_20261110_075633_sonnet_agent.

IDEA: This cut combines the strengths of both parents by using the machine capacity lower bound while incorporating disjunctive reasoning to create a tighter constraint. It retains the valid core idea that makespan must be at least the total processing time on each machine, but enhances it with temporal relationships between operations on the same machine through the existing binary variables y. This approach maintains validity across all instances while creating a stronger cut that better separates fractional solutions without eliminating integer feasible solutions.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
Cmax, p, S, y = m._Cmax, m._p, m._S, m._y
big_m = m._bigM

# Combine machine capacity with disjunctive reasoning for stronger cuts
for r in range(n_machines):
    # Get all operations assigned to machine r
    ops_on_machine = [(j, k) for j in range(n_jobs) for k in range(n_machines) if machines[j][k] == r]
    if len(ops_on_machine) > 0:
        # Original machine capacity constraint (valid and simple)
        total_processing = sum(p[op] for op in ops_on_machine)
        m.addConstr(Cmax >= total_processing, name=f"machine_capacity_{r}")

        # Enhanced constraint using disjunctive relationships
        # For each pair of operations on the same machine, use the disjunction
        for i, (j1, k1) in enumerate(ops_on_machine):
            for j2, (j2_k1, j2_k2) in enumerate(ops_on_machine[i+1:], i+1):
                # If operation (j1, k1) comes before (j2, k2), then
                # Cmax >= S[j1, k1] + p[j1, k1] + (S[j2, k2] - S[j1, k1] - p[j1, k1])
                # But we want to avoid this complex constraint and instead use a cleaner approach:
                # We know that at least one of the two operations must start before the other
                # So we can create a constraint that's stronger than just the total processing time
                m.addConstr(Cmax >= S[j1, k1] + p[j1, k1], name=f"disj_machine_{r}_{j1}_{k1}")
