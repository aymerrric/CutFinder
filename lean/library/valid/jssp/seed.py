"""
Library entry seed: claim valid, problem jssp.
Lean proof: seed.lean (same folder). Source: seed.

IDEA: Machine load bound: a machine processes its operations one at a time, so the schedule lasts at least the sum of the processing times of the operations on that machine: for every machine r, Cmax >= sum of p[j, k] over the operations (j, k) with machines[j][k] == r. Valid for every feasible schedule; the LP relaxation, whose big-M disjunctions are almost free, ignores it.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
Cmax, p = m._Cmax, m._p
for r in range(n_machines):
    load = sum(p[j, k] for (j, k) in p if machines[j][k] == r)
    m.addConstr(Cmax >= load, name=f"machine_load[{r}]")
