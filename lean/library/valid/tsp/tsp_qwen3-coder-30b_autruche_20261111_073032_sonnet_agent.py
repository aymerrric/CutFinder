"""
Library entry tsp_qwen3-coder-30b_autruche_20261111_073032_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_autruche_20261111_073032_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_autruche_20261111_073032_sonnet_agent.

IDEA: This hybrid cut combines the pairwise elimination constraints from Parent 2 (which prevent bidirectional edges and ensure validity) with the degree balance constraints from Parent 1 (targeting small subsets). However, it introduces a novel strengthening mechanism by adding flow balance constraints that target individual cities (similar to Parent 1's approach but more focused), which helps eliminate fractional solutions while maintaining polynomial complexity and validity across all instances.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
n = m._n

# Take pairwise constraints from Parent 2 for validity
for i in range(2, n + 1):
    for j in range(i+1, n + 1):
        m.addConstr(x[i, j] + x[j, i] <= 1, name=f"pairwise_{i}_{j}")

# Take degree balance constraints from Parent 1 for small subsets (size 1 and 2)
for size in [1, 2]:
    if size <= n - 1:
        for subset in itertools.combinations(range(2, n + 1), size):
            delta_plus = sum(x[i, j] for i in subset for j in range(1, n + 1) if j not in subset and i != j)
            delta_minus = sum(x[i, j] for j in subset for i in range(1, n + 1) if i not in subset and i != j)
            m.addConstr(delta_plus >= delta_minus, name=f"degree_balance_{size}_{subset}")

# Add a new flow balance constraint based on Parent 1's approach but targeting individual cities
# This strengthens the formulation by ensuring proper flow conservation around each city
for i in range(2, n + 1):
    # For each non-depot city i, ensure that the number of edges entering i 
    # is at least the number of edges leaving i minus a correction term
    m.addConstr(sum(x[j, i] for j in range(1, n + 1) if j != i) >= 
                sum(x[i, j] for j in range(1, n + 1) if j != i) - 1,
                name=f"flow_balance_{i}")
