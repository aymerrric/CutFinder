"""
Library entry tsp_qwen3-coder-30b_bengali_20261116_215943_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_bengali_20261116_215943_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_bengali_20261116_215943_sonnet_agent.

IDEA: This cut combines the most effective elements of both parents by retaining the essential 2-cycle elimination constraints and implementing a robust hybrid neighborhood sizing strategy. It uses logarithmic scaling for close cities (like Parent 1) but with more controlled growth than Parent 2's approach, while maintaining the MTZ-based validity structure that strengthens the formulation. The cut balances effectiveness with computational efficiency by using adaptive neighborhood sizes that provide strong local cutting power for close cities while preventing excessive constraint proliferation.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
n = m._n

# Retain the fundamental 2-cycle elimination constraints
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j), name="two_cycle")

# Hybrid approach combining the best aspects of both parents with controlled growth
for i in range(1, n+1):
    for j in range(i+1, n+1):
        # Adaptive neighborhood sizing with controlled growth rates
        dist = j - i
        if dist <= 5:
            # Very close cities: large neighborhood with logarithmic scaling
            max_k = min(j + int(20 * (1 + math.log(dist + 1))), n + 1)
        elif dist <= 15:
            # Close cities: medium neighborhood with moderate scaling
            max_k = min(j + int(15 * (1 + math.log(dist - 4))), n + 1)
        elif dist <= 30:
            # Medium distance: smaller neighborhood with controlled growth
            max_k = min(j + int(10 * (1 + math.log(dist - 14))), n + 1)
        else:
            # Distant cities: small neighborhood to control growth
            max_k = min(j + int(5 * (1 + math.log(dist - 29))), n + 1)

        for k in range(j+1, max_k):
            # MTZ-based validity structure that strengthens the formulation
            m.addConstr(x[i, j] + x[j, k] + x[k, i] <= 2)
