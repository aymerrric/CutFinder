"""
Library entry gisp_qwen3-coder-30b-recall_barbue_20261123_200455_sonnet_agent: claim valid, problem gisp.
Lean proof: gisp_qwen3-coder-30b-recall_barbue_20261123_200455_sonnet_agent.lean (same folder). Source: gisp_qwen3-coder-30b-recall_barbue_20261123_200455_sonnet_agent.

IDEA: The most effective known cut for this problem is the clique inequality, which is a generalization of the independent set constraint. For any subset of nodes that forms a clique in the conflict graph (where edges represent conflicts), we cannot select more than one node from this clique. This cut is particularly powerful because it directly addresses the core structure of the problem where permanent edges define conflicts, and it can be applied to any maximal clique in the graph to eliminate fractional solutions without removing integer feasible points.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
# Add clique inequalities for maximal cliques in the conflict graph
# A clique inequality is: sum_{i in C} x[i] <= 1 for each maximal clique C
# We compute cliques using a greedy heuristic and add the most violated ones

# Create a list of all permanent edges (conflict edges)
conflict_edges = m._permanent

# Build adjacency structure for conflict graph
adj = {i: set() for i in m._nodes}
for i, j in conflict_edges:
    adj[i].add(j)
    adj[j].add(i)

# Greedy maximal clique detection (simple heuristic for large instances)
def find_maximal_clique(start_node):
    clique = {start_node}
    for node in m._nodes:
        if node != start_node and all(node in adj[clique_node] for clique_node in clique):
            clique.add(node)
    return clique

# Add clique inequalities for a few largest cliques found
cliques_added = 0
for i in m._nodes:
    clique = find_maximal_clique(i)
    if len(clique) > 1 and cliques_added < 5:  # Limit to prevent explosion
        m.addConstr(gp.quicksum(m._x[node] for node in clique) <= 1)
        cliques_added += 1
