"""
Library entry tsp_qwen3-coder-30b_linotte_20261111_014454_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_linotte_20261111_014454_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_linotte_20261111_014454_sonnet_agent.

IDEA: This cut combines the most effective elements from both parents by preserving the essential pairwise edge constraints that prevent 2-cycles (always valid), while intelligently merging their triangle inequality approaches. It maintains the depot-focused triangle inequalities from Parent 2 but enhances them with a more sophisticated selection criterion based on product divisibility patterns from Parent 1, using a balanced modular arithmetic condition (product divisible by 6) to reduce constraint count while preserving separation power. This hybrid approach ensures that the new cut is both computationally efficient and effective at strengthening the formulation.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
n = m._n

# Maintain pairwise edge constraints to prevent 2-cycles (always valid)
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j), name="pairwise_edge")

# Combine the best aspects: depot triangles from Parent 2 with enhanced selectivity
for i in range(2, n + 1):
    for j in range(i + 1, n + 1):
        # Use a balanced pattern that's more selective than Parent 2 but still effective
        if (i + j) % 4 == 0:
            m.addConstr(x[1, i] + x[i, j] + x[j, 1] <= 2, name=f"balanced_depot_triangle_{i}_{j}")

# Add enhanced triangle constraints with improved selectivity from Parent 1
for i in range(2, n + 1):
    for j in range(i + 1, n + 1):
        for k in range(j + 1, n + 1):
            # Use product divisibility by 6 as a more refined selection criterion
            if (i * j * k) % 6 == 0 and i + j + k < 2 * n:
                m.addConstr(x[i, j] + x[j, k] + x[k, i] <= 2, name=f"enhanced_product_triangle_{i}_{j}_{k}")
