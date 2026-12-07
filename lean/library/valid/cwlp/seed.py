"""
Library entry seed: claim valid, problem cwlp.
Lean proof: seed.lean (same folder). Source: seed.

IDEA: Minimum number of open warehouses: the open warehouses must hold the total demand, so at least k_min of them are open, k_min being the smallest k whose k largest capacities sum to the total demand: sum_j y[j] >= k_min. Valid for every feasible solution; the LP can open fractions of warehouses, which this integer count forbids.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
y, d, u = m._y, m._d, m._u
total = sum(d.values())
caps = sorted(u.values(), reverse=True)
k_min = next(k for k in range(1, len(caps) + 1) if sum(caps[:k]) >= total)
m.addConstr(y.sum() >= k_min, name="min_open")
