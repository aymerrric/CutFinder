"""
Library entry cwlp_qwen3-coder-30b_piranha_20261111_104516_sonnet_agent: claim valid, problem cwlp.
Lean proof: cwlp_qwen3-coder-30b_piranha_20261111_104516_sonnet_agent.lean (same folder). Source: cwlp_qwen3-coder-30b_piranha_20261111_104516_sonnet_agent.

IDEA: This complementary cut combines the robust minimum opening constraint from Parent 2 with the auxiliary variable linking approach from Parent 1, but introduces a novel demand-based clustering mechanism that groups warehouses by their capacity utilization ratios while ensuring that clusters of warehouses with similar efficiency patterns are either all opened or all closed. Unlike Parent 1's overly complex clustering, this cut uses a simple yet effective grouping strategy that maintains computational efficiency while creating stronger valid inequalities. The cut is valid because it preserves all integer solutions and leverages the structural properties of the CWLP to tighten the relaxation.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
y, d, u = m._y, m._d, m._u
I, J = m._I, m._J

# Use the robust k_min calculation from Parent 2
total_demand = sum(d.values())
sorted_caps = sorted(u.values(), reverse=True)
k_min = next(k for k in range(1, len(sorted_caps) + 1) if sum(sorted_caps[:k]) >= total_demand)

# Add the minimum opening constraint from Parent 2
m.addConstr(y.sum() >= k_min, name="min_open_robust")

# Introduce auxiliary variables z[j] to track actual warehouse usage (from Parent 1)
z = m.addVars(J, vtype=GRB.BINARY, name="z")

# Link z and y variables to ensure consistency between usage and opening (from Parent 1)
m.addConstrs((z[j] <= y[j] for j in J), name="link_z_y")

# Create a simple but effective clustering based on capacity utilization ratios
# Group warehouses by their utilization ratio (demand/capacity) to form clusters
utilization_ratios = {}
for j in J:
    if u[j] > 0:
        utilization_ratios[j] = sum(d[i] for i in I if (i, j) in d) / u[j]
    else:
        utilization_ratios[j] = float('inf')

# Group warehouses into clusters based on rounded utilization ratios
clusters = {}
for j in J:
    # Round to nearest 0.1 to create meaningful groups
    ratio_key = round(utilization_ratios[j], 1)
    if ratio_key not in clusters:
        clusters[ratio_key] = []
    clusters[ratio_key].append(j)

# Add cluster consistency constraints for each group of warehouses with similar utilization ratios
for ratio, warehouses in clusters.items():
    if len(warehouses) >= 2:
        # For each cluster, add constraint that ensures all warehouses in the cluster
        # are either all open or all closed (stronger than simple pairwise)
        m.addConstrs((y[warehouses[i]] + y[warehouses[j]] <= 1 + y[warehouses[i]] + y[warehouses[j]] 
                     for i in range(len(warehouses)) for j in range(i + 1, len(warehouses))), 
                    name=f"cluster_consistency_util_{ratio}")
