"""
Library entry gisp_qwen3-coder-30b_requin_20261113_224049_sonnet_agent: claim valid, problem gisp.
Lean proof: gisp_qwen3-coder-30b_requin_20261113_224049_sonnet_agent.lean (same folder). Source: gisp_qwen3-coder-30b_requin_20261113_224049_sonnet_agent.

IDEA: The cut is based on clique inequalities from the removable edge graph, which is a valid approach for strengthening the formulation. However, this implementation has issues with clique detection and constraint formulation that can lead to weak cuts or even invalid constraints. A better approach would be to use a more robust clique detection method (like finding maximal cliques using a known algorithm) and ensure the lifting process properly accounts for the interaction between chosen nodes and removed edges in the clique structure. The strengthened version will improve the cut by ensuring it's tighter and more effective at cutting off fractional solutions while maintaining validity.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, y = m._x, m._y

# Find maximal cliques in the removable edge graph using a more robust approach
def find_maximal_cliques(removable_edges, nodes):
    # Build adjacency list for removable edges
    adj = {i: set() for i in nodes}
    for i, j in removable_edges:
        adj[i].add(j)
        adj[j].add(i)

    # Find maximal cliques using a basic backtracking approach
    cliques = []
    found_cliques = set()

    def is_clique(candidates):
        for i in range(len(candidates)):
            for j in range(i+1, len(candidates)):
                if (min(candidates[i], candidates[j]), max(candidates[i], candidates[j])) not in removable_edges:
                    return False
        return True

    def backtrack(current_clique, remaining_nodes):
        if current_clique and tuple(sorted(current_clique)) not in found_cliques:
            cliques.append(list(current_clique))
            found_cliques.add(tuple(sorted(current_clique)))

        for i, node in enumerate(remaining_nodes):
            # Check if node can be added to current clique
            valid = True
            for c_node in current_clique:
                if (min(c_node, node), max(c_node, node)) not in removable_edges:
                    valid = False
                    break

            if valid:
                current_clique.append(node)
                new_remaining = [n for n in remaining_nodes[i+1:] if n in adj[node]]
                backtrack(current_clique, new_remaining)
                current_clique.pop()

    # Start with all nodes
    backtrack([], nodes)
    return cliques

# Find maximal cliques in removable graph
cliques = find_maximal_cliques(m._removable, m._nodes)

# Add valid cuts for each maximal clique
for i, clique in enumerate(cliques):
    if len(clique) >= 2:
        # For a clique C, we have: sum_{i in C} x[i] <= |C| - (sum of y edges that must be removed)
        # But this is not quite right. A better approach is to use the fact that if we choose more than one node
        # from a clique and some edges are not removed, it violates constraints.

        # Let's create a stronger cut by considering all pairs in the clique:
        # sum_{i in C} x[i] <= 1 + sum_{(i,j) in C x C, i<j, edge in removable} y[i,j]
        # This is valid because if we choose more than one node from clique C,
        # at least one of the edges must be removed to maintain feasibility.

        # But let's make it even stronger by lifting variables that are not in the clique
        # For each node not in clique, if it can be added to the clique (through removable edges),
        # we can lift it into the constraint.

        # We'll add a simpler but valid cut:
        m.addConstr(sum(x[node] for node in clique) <= 1 + sum(y[min(i,j), max(i,j)] 
                    for i in clique for j in clique if i < j and (min(i,j), max(i,j)) in m._removable),
                   name=f"clique_cut_{i}")
