"""
Library entry cwlp_sonnet_loriol_20261123_020929_sonnet_agent: claim valid, problem cwlp.
Lean proof: cwlp_sonnet_loriol_20261123_020929_sonnet_agent.lean (same folder). Source: cwlp_sonnet_loriol_20261123_020929_sonnet_agent.

IDEA: Combine Parent 2's best-performing structure (links x[i,j] <= y[j] on the 2 cheapest warehouses, min-open cardinality row, global count rows) with Parent 1's idea of a demand-aware lifted row. Instead of a count row alone, I add a strengthened global count row per warehouse and a single block row for the largest customers per warehouse. All rows are valid: if y[j]=0 every x[i,j]=0. If y[j]=1, any set of customers served by j fits in u[j], so it has at most n customers, where n is the number of smallest demands that fit in u[j]. The same argument applies to the subset of the largest 60 customers, which gives a tighter count. Only one block (not four) is added, so the model stays light: at most 2|I| links, one cardinality row, and at most 2|J| count rows. Fixing x[i,j]=0 when d[i]>u[j] is valid because that assignment is infeasible.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, y, I, J = m._x, m._y, m._I, m._J
d, u = m._d, m._u

for i in I:
    for j in J:
        if d[i] > u[j]:
            x[i, j].UB = 0

for i in I:
    for j in sorted(J, key=lambda jj: c[i, jj])[:2]:
        m.addConstr(x[i, j] <= y[j], name=f"link_{i}_{j}")

D = sum(d[i] for i in I)
caps = sorted((u[j] for j in J), reverse=True)
acc = 0
k = 0
for cap in caps:
    if acc >= D:
        break
    acc += cap
    k += 1
if k > 1:
    m.addConstr(gp.quicksum(y[j] for j in J) >= k, name="min_open")

dem_sorted = sorted(d[i] for i in I)
for j in J:
    s = 0
    n = 0
    for dv in dem_sorted:
        if s + dv > u[j]:
            break
        s += dv
        n += 1
    if n < len(dem_sorted):
        m.addConstr(gp.quicksum(x[i, j] for i in I) <= n * y[j], name=f"count_{j}")

I_desc = sorted(I, key=lambda i: -d[i])
blk = I_desc[:60]
if len(blk) >= 2:
    blk_dem = sorted(d[i] for i in blk)
    for j in J:
        s = 0
        n = 0
        for dv in blk_dem:
            if s + dv > u[j]:
                break
            s += dv
            n += 1
        if n < len(blk):
            m.addConstr(gp.quicksum(x[i, j] for i in blk) <= n * y[j],
                        name=f"blk_{j}")
