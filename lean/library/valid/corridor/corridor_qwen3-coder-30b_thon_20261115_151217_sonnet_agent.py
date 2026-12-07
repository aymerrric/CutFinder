"""
Library entry corridor_qwen3-coder-30b_thon_20261115_151217_sonnet_agent: claim valid, problem corridor.
Lean proof: corridor_qwen3-coder-30b_thon_20261115_151217_sonnet_agent.lean (same folder). Source: corridor_qwen3-coder-30b_thon_20261115_151217_sonnet_agent.

IDEA: This hybrid cut combines the connectivity enforcement of Parent 2 (ensuring each reserve has at least one adjacent purchased cell) with the flow conservation strengthening of Parent 1 (adding bounds on flow entering cells). The new cut strengthens the model by ensuring that if a reserve is part of the solution, it must be connected through purchased adjacent cells, while also reinforcing the flow constraints to prevent invalid flow patterns. This maintains validity across all instances while providing better separation power.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, nodes, edges, reserves = m._x, m._nodes, m._edges, m._reserves
# Add connectivity constraints from Parent 2
for r in reserves:
    adjacent_cells = [j for (i, j) in edges if i == r] + [i for (i, j) in edges if j == r]
    m.addConstr(gp.quicksum(x[j] for j in adjacent_cells) >= 1, name=f"reserve_connectivity_{r}")
# Add flow bounds from Parent 1 to strengthen connectivity
n = len(nodes)
m.addConstrs((m._f[i, j] <= n * x[i] for (i, j) in m._arcs), name="flow_in")
m.addConstrs((m._f[i, j] <= n * x[j] for (i, j) in m._arcs), name="flow_out")
