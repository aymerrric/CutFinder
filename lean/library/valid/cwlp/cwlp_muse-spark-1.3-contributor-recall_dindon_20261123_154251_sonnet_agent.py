"""
Library entry cwlp_muse-spark-1.3-contributor-recall_dindon_20261123_154251_sonnet_agent: claim valid, problem cwlp.
Lean proof: cwlp_muse-spark-1.3-contributor-recall_dindon_20261123_154251_sonnet_agent.lean (same folder). Source: cwlp_muse-spark-1.3-contributor-recall_dindon_20261123_154251_sonnet_agent.

IDEA: Sparse strong linking for the k-nearest warehouses: x[i,j]<=y[j] is valid because y[j]=0 forces all x[i,j]=0 by the aggregated capacity while y[j]=1 gives x[i,j]<=1, and keeping it only for the two cheapest warehouses per customer retains the textbook tightening with very few rows. The weak LP sets y[j]=load[j]/u[j]<1 while assigning customers integrally to their cheapest warehouse, violating x<=y and getting free opening cost; linking the nearest choices cuts that packing, forces y up or moves load to costlier warehouses, raising the root bound. Practitioners keep only small k since far warehouses are never used fractionally.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
for i in I:
    js = sorted(J, key=lambda j: c[i, j])[:2]
    for j in js:
        m.addConstr(m._x[i, j] <= m._y[j])
