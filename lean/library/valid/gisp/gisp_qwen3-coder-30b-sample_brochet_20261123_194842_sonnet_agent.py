"""
Library entry gisp_qwen3-coder-30b-sample_brochet_20261123_194842_sonnet_agent: claim valid, problem gisp.
Lean proof: gisp_qwen3-coder-30b-sample_brochet_20261123_194842_sonnet_agent.lean (same folder). Source: gisp_qwen3-coder-30b-sample_brochet_20261123_194842_sonnet_agent.

IDEA: The proposed cut is a clique inequality derived from the structure of removable edges. In GISP, nodes chosen together cannot share a permanent edge, and if they share a removable edge, that edge must be removed. A key observation is that if we have a set of nodes where every pair is connected by a removable edge (a clique in the removable graph), then at most one node from this clique can be selected unless all removable edges are removed. This leads to a valid cut: for each maximal clique C in the removable graph, we add the constraint sum_{i in C} x[i] - sum_{(i,j) in removable, i,j in C} y[i,j] <= 1. This cut strengthens the relaxation by preventing fractional solutions where multiple nodes from a removable clique are selected without removing all edges between them.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
# Find maximal cliques in the removable graph and add clique inequalities
from itertools import combinations

# Create adjacency list for removable edges
adj = {i: set() for i in m._nodes}
for i, j in m._removable:
    adj[i].add(j)
    adj[j].add(i)

# Find maximal cliques using a simple greedy approach (can be improved but kept polynomial)
max_cliques = []
visited = set()

for node in m._nodes:
    if node not in visited:
        # Simple greedy clique finding: start with node, add neighbors that are also neighbors of all previous nodes
        clique = {node}
        for neighbor in adj[node]:
            if all(neighbor in adj[v] for v in clique):
                clique.add(neighbor)

        # Check if this is a maximal clique by ensuring no larger clique exists
        # This is a simplified check - in practice, one would use a proper maximal clique algorithm
        # For now, we'll just add the initial greedy clique (which is often maximal for sparse graphs)
        max_cliques.append(clique)
        visited.update(clique)

# Add clique inequalities for each maximal clique found
for clique in max_cliques:
    if len(clique) > 1:
        # Sum of x variables for nodes in clique minus sum of y variables for removable edges in clique <= 1
        clique_nodes = list(clique)
        clique_edges = [(i, j) for i, j in m._removable if i in clique and j in clique]

        if clique_edges:
            # Constraint: sum x[i] - sum y[i,j] <= 1
            expr = gp.quicksum(m._x[i] for i in clique_nodes) - gp.quicksum(m._y[i, j] for (i, j) in clique_edges)
            m.addConstr(expr <= 1)
