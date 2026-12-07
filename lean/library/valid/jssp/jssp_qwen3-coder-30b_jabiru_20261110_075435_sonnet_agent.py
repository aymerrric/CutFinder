"""
Library entry jssp_qwen3-coder-30b_jabiru_20261110_075435_sonnet_agent: claim valid, problem jssp.
Lean proof: jssp_qwen3-coder-30b_jabiru_20261110_075435_sonnet_agent.lean (same folder). Source: jssp_qwen3-coder-30b_jabiru_20261110_075435_sonnet_agent.

IDEA: This hybrid cut combines the transitive reasoning approach from Parent 1 with the valid closure structure from Parent 2. It uses the transitive relationship concept to strengthen bounds on makespan, but applies it in a way that only uses existing disjunctive variables rather than introducing new ones. The cut considers not just direct successor operations but also builds upon the fundamental disjunctive constraints to create tighter bounds that help Gurobi prove better lower bounds without overcomplicating the model.

Note from a counterexample search: this cut removes a feasible point (instance tiny_jssp_3x2_13, row `-1 S[0,1] + 1 Cmax + -2 y[0,1,1,1] + -4 y[0,1,2,1] >= 2`), so it is NOT valid. Do not try `cut_valid`: prove `theorem cut_safe : formulation.SafeCut Cut` (the cut keeps at least one optimal solution).
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
Cmax, p, y, bigM = m._Cmax, m._p, m._y, m._bigM
S = m._S

# Hybrid cut combining transitive reasoning with valid closure structure
for r in range(n_machines):
    machine_ops = [(j, k) for j in range(n_jobs) for k in range(n_machines) if machines[j][k] == r]
    if len(machine_ops) > 1:
        for (j1, k1) in machine_ops:
            # Use existing disjunctive variables to create transitive bounds
            # but structure the constraint like Parent 1's approach
            transitive_terms = []
            for (j2, k2) in machine_ops:
                if (j1, k1) < (j2, k2):
                    # Direct relationship from existing variables
                    transitive_terms.append(p[j2, k2] * y[j1, k1, j2, k2])

                    # Add constraint to enforce transitive ordering for this path
                    # This ensures the structure is valid and strengthens the model
                    m.addConstr(S[j1, k1] + p[j1, k1] <= S[j2, k2] + bigM * (1 - y[j1, k1, j2, k2]),
                               name=f"hybrid_transitive_{r}_{j1}_{k1}_{j2}_{k2}")

            # Main constraint using transitive reasoning from Parent 1
            if transitive_terms:
                m.addConstr(Cmax >= S[j1, k1] + p[j1, k1] + sum(transitive_terms),
                           name=f"hybrid_transitive_bound_{r}_{j1}_{k1}")
