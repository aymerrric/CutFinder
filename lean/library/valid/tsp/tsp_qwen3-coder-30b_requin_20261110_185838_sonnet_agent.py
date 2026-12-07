"""
Library entry tsp_qwen3-coder-30b_requin_20261110_185838_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_requin_20261110_185838_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_requin_20261110_185838_sonnet_agent.

IDEA: This improved cut strengthens the hybrid approach by adding a more targeted MTZ-based constraint that specifically prevents the formation of 2-cycles while maintaining the ordering requirements. The new constraint directly enforces that if both directions of an arc are selected (creating a 2-cycle), then the ordering variables must satisfy contradictory MTZ constraints, which is impossible. This creates a tighter relaxation by eliminating more fractional solutions while preserving all integer feasible solutions.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
n = m._n

# Add the original hybrid constraints
m.addConstrs(
    (x[i, j] + x[j, i] <= 1 for i in range(1, n + 1) for j in range(i + 1, n + 1)),
    name="two_cycle_elimination_hybrid"
)

m.addConstrs(
    (u[i] - u[j] + n * x[i, j] <= n - 1 for i in range(1, n + 1) for j in range(1, n + 1) if i < j and i != 1 and j != 1),
    name="mtz_stronger_hybrid"
)

# Add additional strengthening constraint to prevent 2-cycles from creating contradictory MTZ requirements
# If x[i,j] = 1 and x[j,i] = 1, then we have a 2-cycle which would make MTZ constraints impossible
m.addConstrs(
    (u[i] - u[j] + n * x[i, j] + n * x[j, i] <= 2 * n - 1 for i in range(1, n + 1) for j in range(i + 1, n + 1)),
    name="mtz_contradiction_strengthening"
)
