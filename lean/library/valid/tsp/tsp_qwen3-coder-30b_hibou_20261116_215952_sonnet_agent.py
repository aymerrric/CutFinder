"""
Library entry tsp_qwen3-coder-30b_hibou_20261116_215952_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_hibou_20261116_215952_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_hibou_20261116_215952_sonnet_agent.

IDEA: I'll create a simpler and more efficient hybrid cut that focuses on the most effective constraint from parent 2 (2-cycle elimination) while adding just enough subtour elimination to be effective. Instead of generating constraints for all subsets which caused timeouts, I'll implement a targeted approach using only a few carefully chosen constraints that capture the essence of both parents' ideas without excessive computational overhead.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
n = m._n
# Simple and efficient hybrid cut
# Keep 2-cycle elimination from parent 2 for computational efficiency
m.addConstrs((x[i, j] + x[j, i] <= 1 for (i, j) in x.keys() if i < j), name="two_cycle")
# Add a few strategic subtour elimination constraints instead of all subsets
# Only add constraints for small subsets to avoid excessive constraints
for S in itertools.combinations(range(1, n+1), 2):
    if len(S) >= 2 and len(S) <= n-2:
        m.addConstr(sum(x[i,j] + x[j,i] for i in S for j in range(1,n+1) if j not in S) >= 2, name=f"subtour_{len(S)}")
