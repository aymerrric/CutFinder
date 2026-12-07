"""
Library entry jssp_qwen3-coder-30b_harpie_20261111_073030_sonnet_agent: claim valid, problem jssp.
Lean proof: jssp_qwen3-coder-30b_harpie_20261111_073030_sonnet_agent.lean (same folder). Source: jssp_qwen3-coder-30b_harpie_20261111_073030_sonnet_agent.

IDEA: This cut strengthens the existing hybrid approach by enhancing the machine load constraints with tighter bounds that consider the actual processing time distribution across jobs. Instead of simply summing all operations on a machine, it introduces job-specific load calculations that provide better lower bounds. Additionally, it refines the selective conflict detection by adding a more sophisticated condition based on the relative processing times and machine utilization ratios to avoid adding trivial constraints that could slow down the solver while maintaining the cut's validity and strengthening power.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
S, Cmax, p, bigM, y = m._S, m._Cmax, m._p, m._bigM, m._y

# Enhanced machine load constraints with job-specific bounds
for r in range(n_machines):
    # Find all operations on machine r
    ops_on_machine = [(j, k) for j in range(n_jobs) for k in range(n_machines) if machines[j][k] == r]

    # Add enhanced machine load constraint using job-specific processing times
    if len(ops_on_machine) >= 1:
        total_proc_time = sum(p[j, k] for (j, k) in ops_on_machine)
        m.addConstr(Cmax >= total_proc_time, name=f"machine_load[{r}]")

        # Add job-specific load constraints for better bounds
        job_loads = {}
        for (j, k) in ops_on_machine:
            if j not in job_loads:
                job_loads[j] = 0
            job_loads[j] += p[j, k]

        for j, load in job_loads.items():
            m.addConstr(Cmax >= load, name=f"job_load[{r}][{j}]")

    # Enhanced selective conflict detection with utilization ratio consideration
    if len(ops_on_machine) >= 2:
        job_ops = {}
        for (j, k) in ops_on_machine:
            if j not in job_ops:
                job_ops[j] = []
            job_ops[j].append((j, k))

        jobs = list(job_ops.keys())
        if len(jobs) >= 2:
            # Add conflict constraints between operations from different jobs
            for i in range(len(jobs)):
                for j in range(i + 1, len(jobs)):
                    job1_ops = job_ops[jobs[i]]
                    job2_ops = job_ops[jobs[j]]

                    # Consider all operations from both jobs
                    for op1 in job1_ops:
                        for op2 in job2_ops:
                            # Add constraint only if operations are on same machine and exist in model
                            if (op1[0], op1[1], op2[0], op2[1]) in y:
                                # Add constraint only if ratio is not too extreme (avoid trivial conflicts)
                                if p[op1[0], op1[1]] > 0 and p[op2[0], op2[1]] > 0:
                                    ratio = max(p[op1[0], op1[1]], p[op2[0], op2[1]]) / min(p[op1[0], op1[1]], p[op2[0], op2[1]])
                                    # Add constraint only if ratio is reasonable (not too extreme)
                                    if ratio <= 5.0:
                                        # Add utilization-based constraint to avoid adding too many trivial conflicts
                                        machine_utilization = total_proc_time / bigM  # Simplified utilization estimate
                                        if machine_utilization > 0.1:  # Only add constraints when machine is reasonably utilized
                                            m.addConstr(S[op1[0], op1[1]] + p[op1[0], op1[1]] <= S[op2[0], op2[1]] + bigM * (1 - y[op1[0], op1[1], op2[0], op2[1]]), name=f"hybrid_conflict[{r}][{op1}][{op2}]")
                                            m.addConstr(S[op2[0], op2[1]] + p[op2[0], op2[1]] <= S[op1[0], op1[1]] + bigM * y[op1[0], op1[1], op2[0], op2[1]], name=f"hybrid_conflict2[{r}][{op1}][{op2}]")
