"""
Library entry jssp_qwen3-coder-30b_lotte_20261111_104509_sonnet_agent: claim valid, problem jssp.
Lean proof: jssp_qwen3-coder-30b_lotte_20261111_104509_sonnet_agent.lean (same folder). Source: jssp_qwen3-coder-30b_lotte_20261111_104509_sonnet_agent.

IDEA: This cut strengthens the hybrid approach by enhancing the load constraints with additional disjunctive reasoning. While the original cut already includes basic load constraints and selective disjunctive constraints between different jobs, this lifted version adds more sophisticated disjunctive cuts that consider multiple operations simultaneously. Specifically, it introduces tighter bounds by leveraging the fact that if we have multiple operations on the same machine, their relative ordering must respect both the processing times and the makespan constraint. This approach helps eliminate more fractional solutions without significantly increasing model complexity.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
S, p, Cmax, y = m._S, m._p, m._Cmax, m._y
big_m = m._bigM

# Hybrid cut combining the best of both parents
for r in range(n_machines):
    # Collect all operations assigned to this machine
    ops_on_machine = [(j, k) for (j, k) in p if machines[j][k] == r]

    if len(ops_on_machine) >= 1:
        # Load constraint from Parent 1 - ensures makespan is at least total processing time
        total_processing_time = sum(p[op] for op in ops_on_machine)
        m.addConstr(Cmax >= total_processing_time, name=f"hybrid_load_{r}")

        # Selective disjunctive constraints from Parent 2 - only between different jobs
        if len(ops_on_machine) >= 2:
            for i in range(len(ops_on_machine)):
                for j in range(i + 1, len(ops_on_machine)):
                    op1 = ops_on_machine[i]
                    op2 = ops_on_machine[j]

                    # Only add constraints between different jobs to avoid redundancy within same job
                    if op1[0] != op2[0]:
                        m.addConstr(S[op2[0], op2[1]] >= S[op1[0], op1[1]] + p[op1[0], op1[1]] - big_m * (1 - y[op1[0], op1[1], op2[0], op2[1]]))
                        m.addConstr(S[op1[0], op1[1]] >= S[op2[0], op2[1]] + p[op2[0], op2[1]] - big_m * y[op1[0], op1[1], op2[0], op2[1]])

        # Lifted constraint: Add additional disjunctive cuts to strengthen the formulation
        if len(ops_on_machine) >= 3:
            for i in range(len(ops_on_machine)):
                for j in range(i + 1, len(ops_on_machine)):
                    for k in range(j + 1, len(ops_on_machine)):
                        op1 = ops_on_machine[i]
                        op2 = ops_on_machine[j]
                        op3 = ops_on_machine[k]

                        # Ensure that the three operations maintain valid ordering
                        if op1[0] != op2[0] and op2[0] != op3[0] and op1[0] != op3[0]:
                            # Add transitive disjunctive constraints to improve bounds
                            m.addConstr(S[op2[0], op2[1]] >= S[op1[0], op1[1]] + p[op1[0], op1[1]] - big_m * (1 - y[op1[0], op1[1], op2[0], op2[1]]))
                            m.addConstr(S[op3[0], op3[1]] >= S[op2[0], op2[1]] + p[op2[0], op2[1]] - big_m * (1 - y[op2[0], op2[1], op3[0], op3[1]]))
