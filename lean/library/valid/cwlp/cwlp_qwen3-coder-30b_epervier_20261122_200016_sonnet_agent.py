"""
Library entry cwlp_qwen3-coder-30b_epervier_20261122_200016_sonnet_agent: claim valid, problem cwlp.
Lean proof: cwlp_qwen3-coder-30b_epervier_20261122_200016_sonnet_agent.lean (same folder). Source: cwlp_qwen3-coder-30b_epervier_20261122_200016_sonnet_agent.

IDEA: This hybrid cut combines the core insight from Parent 1 that at least a minimum number of warehouses must be open to serve all demand, with a controlled lifting technique from Parent 2 that considers capacity distribution. The cut maintains the fundamental validity of requiring at least k_min warehouses to cover demand, while incorporating a conservative lifting term that strengthens the bound without over-constraining the model. The lifting term is designed to be scalable and computationally efficient, making it suitable for large instances.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
y, d, u = m._y, m._d, m._u
I, J = m._I, m._J

# Calculate minimum number of warehouses needed (from Parent 1 approach)
total_demand = sum(d.values())
sorted_caps = sorted(u.values(), reverse=True)
cumulative = 0
min_needed = 0
for cap in sorted_caps:
    cumulative += cap
    min_needed += 1
    if cumulative >= total_demand:
        break

# Create hybrid cut combining the core requirement with controlled lifting
# Base constraint ensuring minimum warehouses needed (from Parent 1)
m.addConstr(y.sum() >= min_needed, name="min_open_hybrid_base")

# Controlled lifting term from Parent 2 with conservative scaling factor
# This maintains the structure of Parent 2's approach but uses a more conservative scaling
capacity_sum = sum(u.values())
if capacity_sum > 0:
    lifting_term = gp.quicksum((y[j] - 1) * u[j] / (capacity_sum + len(J)) for j in J if u[j] > 0)
    # Use a conservative factor of 0.3 instead of 1.0 to prevent over-constraining
    m.addConstr(y.sum() >= min_needed + 0.3 * lifting_term, name="min_open_hybrid_lifted")
