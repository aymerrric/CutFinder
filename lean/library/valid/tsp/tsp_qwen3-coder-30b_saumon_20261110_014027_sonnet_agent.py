"""
Library entry tsp_qwen3-coder-30b_saumon_20261110_014027_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_saumon_20261110_014027_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_saumon_20261110_014027_sonnet_agent.

IDEA: I will create a hybrid cut that takes the structural approach of Parent 1 (2-cycle elimination) but incorporates the numerical strengthening from Parent 2 using MTZ variables. The resulting cut will be a more robust version that combines both the basic 2-cycle constraint with an enhanced MTZ strengthening term, which should provide better separation while maintaining validity across all instances.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
n = m._n

# Hybrid cut: combine 2-cycle elimination with enhanced MTZ strengthening
# Take the structure from Parent 1's 2-cycle elimination
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j), name="two_cycle_hybrid")

# Add strengthened MTZ constraint with additional coefficient to improve separation
# This combines the MTZ logic from Parent 2 with the structural approach of Parent 1
m.addConstrs(
    (u[i] - u[j] + (n-1) * x[i, j] <= n - 2 for (i, j) in x.keys() if i < j and i != 1 and j != 1),
    name="mtz_strong_hybrid"
)
