"""
Library entry cwlp_sonnet_albatros_20261123_013859_sonnet_agent: claim valid, problem cwlp.
Lean proof: cwlp_sonnet_albatros_20261123_013859_sonnet_agent.lean (same folder). Source: cwlp_sonnet_albatros_20261123_013859_sonnet_agent.

IDEA: Hybrid of the two parents. The structure comes from Parent 2: prefix rows over customers sorted by decreasing demand, where the prefix is the longest one in which any k members exceed u[j]. Those rows are used for k=2, 3 and also k=4. The k=4 row is new and allows at most 3 customers per open warehouse. The numeric thresholds come from Parent 1: the quarter-size packing idea, the x≤y links on the 2 cheapest warehouses, the cardinality row, and the cover and min-open rows. The k=4 row is added only when its prefix is strictly longer than the k=3 prefix and the cardinality bound nj exceeds 3, so it can bind. Validity: if k consecutive customers in a prefix sorted by decreasing demand have total demand above u[j], then any k members of the prefix do too. This holds because the k smallest in the prefix are the last k. So at most k-1 of them can be assigned to j. When j is closed, the capacity row forces every x[i,j] to 0, so the right-hand side y[j]·(k-1) is satisfied. The cardinality row uses the smallest demands, which gives the maximum possible count. The cover and min-open rows follow because the open capacity must cover total demand. The row count stays near 2|I| + 5|J|.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x, y, I, J = m._x, m._y, m._I, m._J
d, u = m._d, m._u
for i in I:
    order = sorted(J, key=lambda j: c[i, j])
    for j in order[:2]:
        m.addConstr(x[i, j] <= y[j], name=f"hy_lk_{i}_{j}")
ds = sorted(d[i] for i in I)
ordI = sorted(I, key=lambda i: -d[i])
dd = [d[i] for i in ordI]
P = [0]
for v in dd:
    P.append(P[-1] + v)
n_c = len(dd)

def prefix_len(k, cap):
    r = 0
    for t in range(k, n_c + 1):
        if P[t] - P[t - k] > cap:
            r = t
        else:
            break
    return r

for j in J:
    a = 0
    nj = 0
    for v in ds:
        if a + v <= u[j]:
            a += v
            nj += 1
        else:
            break
    fit = [i for i in I if d[i] <= u[j]]
    if nj < len(fit):
        m.addConstr(gp.quicksum(x[i, j] for i in fit) <= nj * y[j], name=f"hy_card_{j}")
    m2 = prefix_len(2, u[j])
    m3 = prefix_len(3, u[j])
    m4 = prefix_len(4, u[j])
    if m2 >= 2:
        m.addConstr(gp.quicksum(x[i, j] for i in ordI[:m2]) <= y[j], name=f"hy_t2_{j}")
    if m3 >= 3:
        m.addConstr(gp.quicksum(x[i, j] for i in ordI[:m3]) <= 2 * y[j], name=f"hy_t3_{j}")
    if m4 >= 4 and m4 > m3 and nj > 3:
        m.addConstr(gp.quicksum(x[i, j] for i in ordI[:m4]) <= 3 * y[j], name=f"hy_t4_{j}")
tot = sum(d[i] for i in I)
m.addConstr(gp.quicksum(u[j] * y[j] for j in J) >= tot, name="hy_cover")
caps = sorted((u[j] for j in J), reverse=True)
acc = 0
p = 0
for cp in caps:
    if acc >= tot:
        break
    acc += cp
    p += 1
m.addConstr(gp.quicksum(y[j] for j in J) >= p, name="hy_min_open")
