"""
Library entry jssp_qwen2.5-coder-14b_allemagne_20261114_004743_sonnet_agent: claim valid, problem jssp.
Lean proof: jssp_qwen2.5-coder-14b_allemagne_20261114_004743_sonnet_agent.lean (same folder). Source: jssp_qwen2.5-coder-14b_allemagne_20261114_004743_sonnet_agent.

IDEA: The hybrid cut combines the dynamic machine load bound approach from Parent 1 with a more refined rolling load bound mechanism inspired by Parent 2. The structural form (using auxiliary variables to track cumulative loads and ensuring the makespan is at least the maximum of these loads) is taken from Parent 1, while the numerical feature of dynamically adjusting the load bound based on the sequence of operations is adapted from Parent 2. This hybrid approach aims to capture intricate dependencies between operations and provide a tighter lower bound, potentially reducing the optimality gap and improving the solver's performance. The precedence constraints within the same job are maintained to ensure correct operation sequencing.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
Cmax, p, machines, n_jobs, n_machines = m._Cmax, m._p, machines, n_jobs, n_machines

# Dynamic machine load bound with rolling adjustment
load = m.addVars(n_machines, n_jobs, lb=0, name="load")
for r in range(n_machines):
    for j in range(n_jobs):
        # Rolling load calculation
        for k in range(n_machines):
            if machines[j][k] == r:
                load[r, j] += p[j, k]
    m.addConstr(Cmax >= gp.quicksum(load[r, j] for j in range(n_jobs)), name=f"dynamic_machine_load[{r}]")

# Precedence within the same job
for j in range(n_jobs):
    for k in range(n_machines - 1):
        m.addConstr(m._S[j, k + 1] >= m._S[j, k] + p[j, k], name=f"job_precedence[{j},{k}]")
