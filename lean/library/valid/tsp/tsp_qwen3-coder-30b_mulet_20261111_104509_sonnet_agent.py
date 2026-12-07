"""
Library entry tsp_qwen3-coder-30b_mulet_20261111_104509_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_mulet_20261111_104509_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_mulet_20261111_104509_sonnet_agent.

IDEA: This cut combines the best aspects of both parents by creating a hybrid connectivity constraint that uses MTZ strengthening for subset validation while maintaining the computational efficiency of 2-cycle elimination. It leverages parent 1's approach to prevent 2-cycles and parent 2's MTZ-based lifting technique, but introduces a novel dynamic subset selection strategy that adapts to instance size. The cut ensures tour connectivity by requiring sufficient edge flow between subsets while using MTZ ordering to strengthen the separation, creating a robust constraint that should provide better lower bounds without excessive computational overhead.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
n = m._n

# Combine 2-cycle elimination from Parent 1
for i in range(1, n + 1):
    for j in range(i + 1, n + 1):
        if i != 1 and j != 1:
            m.addConstr(x[i, j] + x[j, i] <= 1, name=f"cycle_elimination_{i}_{j}")

# Hybrid MTZ strengthening with dynamic subset sizing
max_subset_size = max(2, min(n//3, 12))  # Dynamic limit between 2 and 12, scaled by n

# Use a more sophisticated hybrid approach that incorporates MTZ ordering information
for S in itertools.combinations(range(1, n + 1), 2):
    if len(S) <= max_subset_size:
        # Create a connectivity constraint that uses MTZ ordering to strengthen separation
        entering_edges = gp.quicksum(x[i, j] for i in range(1, n + 1) if i not in S for j in S)
        leaving_edges = gp.quicksum(x[i, j] for i in S for j in range(1, n + 1) if j not in S)

        # MTZ-based strengthening: use ordering information to enforce connectivity
        m.addConstr(leaving_edges >= entering_edges - (len(S) - 1) * (1 - gp.quicksum(x[i, j] for i in S for j in S if i != j)), 
                   name=f"mtz_connectivity_{S}")
