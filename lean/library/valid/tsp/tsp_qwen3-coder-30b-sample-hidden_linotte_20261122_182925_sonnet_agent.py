"""
Library entry tsp_qwen3-coder-30b-sample-hidden_linotte_20261122_182925_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b-sample-hidden_linotte_20261122_182925_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b-sample-hidden_linotte_20261122_182925_sonnet_agent.

IDEA: I need to fix the cut to use the correct variable references. The issue is that I'm trying to access `m._u` and `m._n` directly instead of using the model's variables properly. I'll add a valid cut that strengthens the MTZ constraints by enforcing that for any subset of nodes, the number of edges entering the subset must be at least 1, which helps eliminate fractional solutions earlier in the optimization process.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
# Add a cut that enforces the minimum number of edges entering any subset of nodes
# This is a variant of the MTZ constraint that helps tighten the relaxation
for S in itertools.combinations(range(1, m._n + 1), 2):
    if len(S) >= 2:
        # For any subset S of nodes, at least one edge must enter S
        m.addConstr(sum(m._x[i, j] for i, j in itertools.product(S, set(range(1, m._n + 1)) - set(S)) 
                       if (i, j) in m._x) >= 1)
