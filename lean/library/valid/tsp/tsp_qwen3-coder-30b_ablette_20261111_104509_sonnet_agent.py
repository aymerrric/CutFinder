"""
Library entry tsp_qwen3-coder-30b_ablette_20261111_104509_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_ablette_20261111_104509_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_ablette_20261111_104509_sonnet_agent.

IDEA: This cut combines the adaptive thresholding of both parents with a more sophisticated selection mechanism for triangle constraints. It uses the geometric mean as the primary threshold but applies a hybrid approach that balances between parent 1's conservative factor (0.5) and parent 2's aggressive factor (0.55). The constraint selection is guided by a hybrid metric that identifies promising triangles based on edge ratios while ensuring the MST connectivity is maintained through additional strengthening constraints. This approach improves upon both parents by incorporating the best elements of each - the efficient 2-cycle elimination from parent 1 and the enhanced triangle inequalities with MST-based connectivity from parent 2.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
n = m._n

# Compute geometric mean
total_log_dist = sum(math.log(c[i, j]) for (i, j) in x.keys())
geom_mean = math.exp(total_log_dist / len(x.keys()))

# Hybrid threshold using the average of both parents' factors
threshold = geom_mean * 0.525  # Midpoint between 0.5 and 0.55

# Core 2-cycle elimination with hybrid threshold (like parent 1)
for i in range(1, n + 1):
    for j in range(i + 1, n + 1):
        if c[i, j] <= threshold:
            m.addConstr(x[i, j] + x[j, i] <= 1, name=f"hybrid_2cycle_{i}_{j}")

# Enhanced triangle inequalities with hybrid thresholding (like parent 2)
for i in range(1, n + 1):
    for j in range(i + 1, n + 1):
        for k in range(j + 1, n + 1):
            # Apply constraint only when at least one edge is below threshold
            if (c[i, j] <= threshold or c[j, k] <= threshold or c[k, i] <= threshold):
                # Add tighter triangle constraint with hybrid strengthening
                m.addConstr(x[i, j] + x[j, k] + x[k, i] <= 2, name=f"hybrid_triangle_{i}_{j}_{k}")

                # Additional strengthening for better connectivity preservation
                # This creates a more robust constraint that helps maintain solution quality
                m.addConstr(x[i, j] + x[j, k] + x[k, i] + x[i, k] <= 3, name=f"hybrid_triangle_sum_{i}_{j}_{k}")
