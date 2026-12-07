"""
Library entry tsp_qwen3-coder-30b_dindon_20261110_075438_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_dindon_20261110_075438_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_dindon_20261110_075438_sonnet_agent.

IDEA: Since both parents apply the same 2-cycle elimination constraint, I will enhance this cut by incorporating a logical relationship that also considers the MTZ variables. This hybrid approach strengthens the formulation by combining arc-based restrictions with position-based constraints to better eliminate fractional solutions while maintaining validity across all instance sizes.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
n = m._n
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j), name="two_cycle")
m.addConstrs((u[i] - u[j] + (n - 1) * x[i, j] <= n - 2 for (i, j) in x.keys() if i != 1 and j != 1 and i < j), name="mtz_enhanced")
