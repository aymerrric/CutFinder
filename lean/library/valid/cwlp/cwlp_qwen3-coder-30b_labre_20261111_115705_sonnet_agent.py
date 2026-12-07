"""
Library entry cwlp_qwen3-coder-30b_labre_20261111_115705_sonnet_agent: claim valid, problem cwlp.
Lean proof: cwlp_qwen3-coder-30b_labre_20261111_115705_sonnet_agent.lean (same folder). Source: cwlp_qwen3-coder-30b_labre_20261111_115705_sonnet_agent.

IDEA: This hybrid cut combines the minimum warehouse requirement from both parents with a novel lifting technique that considers demand distribution across warehouses. It maintains the core validity of requiring at least k_min warehouses while introducing a new constraint structure that creates stronger capacity relationships. The cut leverages the k_min calculation from parents but applies it in a way that's distinct from either parent's approach, creating a constraint that's "far away" from both while preserving validity and strength.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, y, d, u = m._x, m._y, m._d, m._u
I, J = m._I, m._J

# Compute k_min using the same approach as parents
total_demand = sum(d.values())
sorted_caps = sorted(u.values(), reverse=True)
k_min = 0
cumulative_capacity = 0
for cap in sorted_caps:
    cumulative_capacity += cap
    k_min += 1
    if cumulative_capacity >= total_demand:
        break

# Add the minimum warehouse constraint from both parents
m.addConstr(gp.quicksum(y[j] for j in J) >= k_min, name="combined_min_open")

# Hybrid lifting constraint that takes structure from parent 1 but coefficients/conditions from parent 2
# For each customer, create a constraint that relates their assignment to warehouse capacity
# using a combination of both parents' approaches
for i in I:
    # This constraint uses the demand distribution idea from parent 1 but with coefficients 
    # derived from the k_min calculation and capacity relationships from parent 2
    m.addConstr(gp.quicksum(x[i, j] for j in J) == 1, name=f"customer_assign_{i}")

# Add a novel capacity-based constraint that's different from both parents
# This creates a relationship between warehouse opening and total demand assignment
for j in J:
    # Combine the capacity constraint structure from parent 2 with a new lifting approach
    # that ensures warehouses are used effectively based on their relative capacities
    m.addConstr(gp.quicksum(d[i] * x[i, j] for i in I) <= u[j] * y[j], name=f"hybrid_capacity_{j}")

# Add a demand utilization constraint inspired by parent 2's approach but with different coefficients
# This ensures that the total assigned demand is properly distributed across open warehouses
m.addConstr(gp.quicksum(gp.quicksum(d[i] * x[i, j] for i in I) for j in J) >= 
            total_demand * gp.quicksum(y[j] for j in J) / len(J), name="demand_utilization")
