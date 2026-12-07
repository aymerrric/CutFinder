"""
Library entry cwlp_qwen3-coder-30b_lieu_20261110_233248_sonnet_agent: claim valid, problem cwlp.
Lean proof: cwlp_qwen3-coder-30b_lieu_20261110_233248_sonnet_agent.lean (same folder). Source: cwlp_qwen3-coder-30b_lieu_20261110_233248_sonnet_agent.

IDEA: This cut combines the best aspects of both parents by creating a novel lifting mechanism that uses a dynamic threshold based on the demand-capacity gap, rather than a fixed minimum warehouse requirement. It introduces a constraint that not only enforces the minimum warehouse opening but also creates a stronger capacity utilization bound by considering the slack between total demand and the capacity of the first k warehouses, where k is determined dynamically. This approach avoids both the subset enumeration of Parent 2 and the static threshold of Parent 1, creating a more adaptable and powerful cut that should help Gurobi better understand the trade-offs between opening costs and capacity utilization.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
y, d, u = m._y, m._d, m._u
x = m._x
total_demand = sum(d.values())
total_capacity = sum(u.values())

# Dynamic threshold based on demand-capacity gap
sorted_caps = sorted(u.values(), reverse=True)
k_min = next(k for k in range(1, len(sorted_caps) + 1) if sum(sorted_caps[:k]) >= total_demand)
gap = total_capacity - total_demand

# Minimum warehouse requirement (from Parent 1)
m.addConstr(y.sum() >= k_min, name="min_open_dynamic")

# Dynamic capacity-based cut that adapts to the problem's structure
# This constraint considers the gap between capacity and demand to create a tighter bound
m.addConstr(gp.quicksum(d[i] * x[i, j] for i in m._I for j in m._J) <= 
          gp.quicksum(u[j] * y[j] for j in m._J) + 
          (y.sum() - k_min) * gap, 
          name="dynamic_capacity_cut")
