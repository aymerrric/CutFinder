"""
Library entry seed: claim valid, problem tsp.
Lean proof: seed.lean (same folder). Source: seed.

IDEA: 2-cycle elimination: a tour never goes i -> j -> i, so for every pair of cities at most one of the two arcs between them is used: x[i, j] + x[j, i] <= 1. Valid for every tour (n >= 3), and it removes the fractional LP points that use both directions at 0.5.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j), name="two_cycle")
