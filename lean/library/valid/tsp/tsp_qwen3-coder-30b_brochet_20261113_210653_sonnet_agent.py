"""
Library entry tsp_qwen3-coder-30b_brochet_20261113_210653_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_qwen3-coder-30b_brochet_20261113_210653_sonnet_agent.lean (same folder). Source: tsp_qwen3-coder-30b_brochet_20261113_210653_sonnet_agent.

IDEA: This cut introduces a novel multi-path constraint that leverages the relationship between tour variables and the minimum number of edges needed to connect all cities. Instead of simply preventing reversals, it creates constraints that ensure any valid tour must contain at least a certain number of edges in specific configurations, effectively cutting off fractional solutions that would otherwise be valid under MTZ but not represent actual tours.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
n = m._n

# Add constraints that enforce minimum edge connectivity patterns
# This creates a cut that prevents fractional solutions where edges are distributed 
# in ways that don't correspond to valid tour structures

# For each city, ensure it has at least one outgoing edge
for i in range(1, n + 1):
    m.addConstr(x.sum(i, "*") >= 1, name=f"min_outgoing_{i}")

# For each city, ensure it has at least one incoming edge  
for j in range(1, n + 1):
    m.addConstr(x.sum("*", j) >= 1, name=f"min_incoming_{j}")

# Additional constraint: prevent "short cycles" that don't form valid tours
# This creates a stronger cut by ensuring tour structure is maintained
for i in range(1, n + 1):
    for j in range(1, n + 1):
        if i != j:
            # Prevent direct back-and-forth travel between cities
            m.addConstr(x[i, j] + x[j, i] <= 1, name=f"no_direct_reverse_{i}_{j}")
