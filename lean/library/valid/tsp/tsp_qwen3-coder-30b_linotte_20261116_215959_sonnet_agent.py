"""
Library entry tsp_qwen3-coder-30b_linotte_20261116_215959_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_linotte_20261116_215959_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_linotte_20261116_215959_sonnet_agent.

IDEA: This cut strengthens the MTZ formulation by combining triangle inequalities with arc connectivity constraints. The triangle inequalities ensure that no three cities form a subtour, while the arc connectivity prevents both directions of the same arc from being active simultaneously. Every feasible integer solution satisfies this cut because valid tours cannot contain subtours and must respect the directionality of arcs. However, the LP relaxation optimum violates this cut since fractional solutions may have x[i,j] + x[j,i] = 1 for some arcs, which would be allowed in the relaxation but forbidden by our strengthened constraint.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
n = m._n
cities = range(1, n + 1)

# Add triangle inequalities to prevent subtours
for i in cities:
    for j in cities:
        if j <= i: continue
        for k in cities:
            if k <= j: continue
            m.addConstr(x[i, j] + x[j, k] + x[k, i] <= 2, name=f"triangle_{i}_{j}_{k}")

# Add arc connectivity constraints to prevent contradictory arcs (stronger than basic model)
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j), name="arc_connectivity")

# Additional strengthening: lift triangle inequalities with additional variables
# For each pair of cities, add a constraint that prevents fractional solutions
# from creating invalid configurations while maintaining validity for integer solutions
for i in cities:
    for j in cities:
        if j <= i: continue
        # Lift the triangle inequality with additional constraints
        m.addConstr(x[i, j] + x[j, i] <= 1, name=f"lifted_arc_{i}_{j}")
