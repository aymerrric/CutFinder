"""
Library entry tsp_muse-spark-1.3-contributor-sample_bengali_20261121_143935_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_muse-spark-1.3-contributor-sample_bengali_20261121_143935_sonnet_agent.lean (same folder). Source: tsp_muse-spark-1.3-contributor-sample_bengali_20261121_143935_sonnet_agent.

IDEA: We combine three ultra-light valid strengthenings: a Held-Karp 1-tree lower bound on w=min(c_ij,c_ji) optimized by subgradient on node potentials added as one objective cut sum c*x>=HK, which is valid because every tour is a 1-tree with degree 2 so L(pi)=1-tree(c+pi)-2sum pi lower-bounds any directed tour; depot linking u_i+(n-2)x_1i<=n, u_i-(n-2)x_i1>=2, x_1i+u_i>=3, x_i1-u_i>=1-n, valid because the successor of city 1 must have position 2 and the predecessor position n; and DFJ subtours x_ij+x_ji<=1 plus 3-node and 5-node SECs on each city's nearest neighbours, valid DFJ for proper subsets. Together they lift the weak MTZ bound toward Held-Karp and cut the local 2/3-cycles that dominate fractional solutions with only O(n) sparse rows plus one dense row, so LPs stay fast while the lower bound jumps.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
x = m._x
u = m._u
N = m._n
for i in range(2, N+1):
    m.addConstr(u[i] + (N-2)*x[1,i] <= N)
    m.addConstr(u[i] - (N-2)*x[i,1] >= 2)
    m.addConstr(x[1,i] + u[i] >= 3)
    m.addConstr(x[i,1] - u[i] >= 1-N)
if N == 2:
    m.addConstr(x.prod(c) >= c[1,2] + c[2,1] - 1e-6)
if N > 2:
    W = [[0.0]*(N+1) for _ in range(N+1)]
    for i in range(1, N+1):
        Wi = W[i]
        for j in range(1, N+1):
            if i != j:
                a = c[i,j]
                b = c[j,i]
                Wi[j] = a if a < b else b
    UB = 0.0
    cur = 1
    rem = set(range(2, N+1))
    while rem:
        nxt = None
        bestd = float('inf')
        for j in rem:
            d = c[cur,j]
            if d < bestd:
                bestd = d
                nxt = j
        UB += bestd
        cur = nxt
        rem.remove(nxt)
    UB += c[cur,1]
    pi = [0.0]*(N+1)
    bestLB = float('-inf')
    alpha = 2.0
    noimp = 0
    for it in range(60):
        intree = [False]*(N+1)
        mind = [float('inf')]*(N+1)
        parv = [-1]*(N+1)
        mind[2] = 0.0
        mst = 0.0
        deg = [0]*(N+1)
        for _ in range(N-1):
            v = -1
            bv = float('inf')
            for k in range(2, N+1):
                if not intree[k] and mind[k] < bv:
                    bv = mind[k]
                    v = k
            intree[v] = True
            if parv[v] != -1:
                mst += bv
                deg[v] += 1
                deg[parv[v]] += 1
            piv = pi[v]
            Wv = W[v]
            for k in range(2, N+1):
                if not intree[k]:
                    nd = Wv[k] + piv + pi[k]
                    if nd < mind[k]:
                        mind[k] = nd
                        parv[k] = v
        b1 = float('inf')
        b2 = float('inf')
        nn1 = -1
        nn2 = -1
        W1 = W[1]
        p1 = pi[1]
        for j in range(2, N+1):
            nd = W1[j] + p1 + pi[j]
            if nd < b1:
                b2 = b1
                nn2 = nn1
                b1 = nd
                nn1 = j
            elif nd < b2:
                b2 = nd
                nn2 = j
        mst += b1 + b2
        deg[1] = 2
        deg[nn1] += 1
        deg[nn2] += 1
        s = 0.0
        for i in range(1, N+1):
            s += pi[i]
        LB = mst - 2.0*s
        if LB > bestLB:
            bestLB = LB
            noimp = 0
        else:
            noimp += 1
            if noimp >= 12:
                alpha *= 0.5
                noimp = 0
                if alpha < 0.05:
                    break
        norm2 = 0
        for i in range(1, N+1):
            g = deg[i]-2
            norm2 += g*g
        if norm2 == 0:
            break
        if UB > LB:
            step = alpha*(UB-LB)/norm2
            for i in range(2, N+1):
                pi[i] += step*(deg[i]-2)
        else:
            break
    m.addConstr(x.prod(c) >= bestLB - 1e-6)
    neigh = {}
    for i in range(1, N+1):
        Wi = W[i]
        lst = [j for j in range(1, N+1) if j != i]
        lst.sort(key=Wi.__getitem__)
        neigh[i] = lst[:5]
    pairs = set()
    for i in range(1, N+1):
        for j in neigh[i]:
            if i < j:
                pairs.add((i, j))
            else:
                pairs.add((j, i))
    for (a, b) in pairs:
        m.addConstr(x[a,b] + x[b,a] <= 1)
    if N > 3:
        for i in range(1, N+1):
            a = neigh[i][0]
            b = neigh[i][1]
            m.addConstr(x[i,a]+x[i,b]+x[a,i]+x[a,b]+x[b,i]+x[b,a] <= 2)
    if N > 5:
        for i in range(1, N+1):
            S5 = [i, neigh[i][0], neigh[i][1], neigh[i][2], neigh[i][3]]
            m.addConstr(gp.quicksum(x[p,q] for p in S5 for q in S5 if p != q) <= 4)
