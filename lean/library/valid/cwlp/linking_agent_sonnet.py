"""
Library entry linking_agent_sonnet: claim valid, problem cwlp.
Lean proof: linking_agent_sonnet.lean (same folder). Source: linking_agent_sonnet.

IDEA: a customer with a positive demand cannot be assigned to a closed warehouse, whose capacity row is 0
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
# The textbook disaggregated linking of the CWLP: a customer is served only by an open warehouse.
# Valid because demands are positive (lean/EvoCut/Problems/Cwlp.lean, hd_pos); the model has only
# the aggregated capacity row. Used to try prove_cut.py; the seed cut is weaker on purpose.
x, y = m._x, m._y
m.addConstrs((x[i, j] <= y[j] for (i, j) in x.keys()), name="linking")
