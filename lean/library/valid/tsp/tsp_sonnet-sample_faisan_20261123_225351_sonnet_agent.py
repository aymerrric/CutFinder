"""
Library entry tsp_sonnet-sample_faisan_20261123_225351_sonnet_agent: claim valid, problem tsp.
Lean proof: tsp_sonnet-sample_faisan_20261123_225351_sonnet_agent.lean (same folder). Source: tsp_sonnet-sample_faisan_20261123_225351_sonnet_agent.

IDEA: Add two light families of valid inequalities. (1) Two-cycle elimination, x[i,j] + x[j,i] <= 1 for all i<j. In any tour with n>=3, the arcs i→j and j→i cannot both be used. MTZ's LP relaxation allows x[i,j] = x[j,i] = 0.5 and more, so this removes many fractional points. (2) Depot-linking bounds on the positions. If city j is the last city (x[j,1]=1), then u[j]=n. If j is the first city after the depot (x[1,j]=1), then u[j]=2. This gives u[j] >= 2 + (n-2)·x[j,1] and u[j] <= n - (n-2)·x[1,j]. These tie the MTZ order variables to the depot arcs and tighten the weak big-M relaxation. Both families hold for every optimal tour when u is the true position. The extra constraints number about n²/2 + 2n, so the LPs stay light.
The code runs right after the model is built (m, its variables and the instance data in scope).
"""
_x, _u, _n = m._x, m._u, m._n
if _n >= 4:
    m.addConstrs(
        (_x[i, j] + _x[j, i] <= 1
         for i in range(1, _n + 1) for j in range(i + 1, _n + 1)),
        name="two_cycle",
    )
    m.addConstrs(
        (_u[j] >= 2 + (_n - 2) * _x[j, 1] for j in range(2, _n + 1)),
        name="u_last",
    )
    m.addConstrs(
        (_u[j] <= _n - (_n - 2) * _x[1, j] for j in range(2, _n + 1)),
        name="u_first",
    )
