import EvoCut.Common
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Basic

/-!
# MCND, compact arc-based formulation with NET flow conservation: `src/models/mcnd.py`,
`create_model(N, A, K, c, f, u, d, O, D)`

Written by hand from the Python model, constraint by constraint (30 Nov 2026). Python → Lean:

| Python                                   | Lean                                                   |
|------------------------------------------|--------------------------------------------------------|
| nodes `N` (a list, `1..n` on our data)   | `Fin p.nN`: the node `N[k]` is the index `k`           |
| arcs `A`, a list of pairs `(i, j)`       | `Fin p.nA`: the arc `A[a]` is the index `a`, from      |
|                                          | `p.tail a` to `p.head a`                               |
| commodities `K` (`1..K` on our data)     | `Fin p.nK`: the commodity `K[k]` is the index `k`      |
| `c[i, j]`, `f[i, j]`, `u[i, j]`          | `p.c a`, `p.f a`, `p.u a : ℝ` for the arc `a = (i, j)` |
| `d[k]`, `O[k]`, `D[k]`                   | `p.d k : ℝ`, `p.O k`, `p.D k : Fin p.nN`               |
| `x[i, j, k]` continuous `>= 0`           | `v.x a k : ℝ`, with `hx_nn`                            |
| `y[i, j]` binary                         | `v.y a : ℤ`, with `hy_bin`                             |
| constraints `flow[i, k]`, `capacity`     | `hflow`, `hcap`                                        |

On our data the node labels are `1..n` and the commodities `1..K`, so a label `i` is the index
`i - 1`. `flow[i, k]` in Python: `out - in = d[k]` at `O[k]`, `in - out = d[k]` at `D[k]`, and
`out - in = 0` elsewhere; here, the single equation `outflow - inflow = supply` with
`supply = d k` at the origin, `-d k` at the destination, `0` elsewhere (the same rows; at a node
that is both, the origin's row, as in Python, but `hOD` excludes it).

Assumptions on the data (`proving/problems.py` checks them on our instances): costs, opening
costs and capacities are not negative, demands are positive, a commodity's origin is not its
destination, no arc is a loop, and two arcs never join the same ordered pair of nodes (Python
indexes `y` by the pair). Not assumed: that the instance is feasible.

The strong linking `x[i, j, k] <= min(u[i, j], d[k]) * y[i, j]` is NOT valid for this model: a
feasible point may send more than `d[k]` of a commodity along a cycle (it is optimal-preserving
with non-negative costs: removing the cycle does not raise the cost).
-/

open BigOperators Finset

namespace EvoCut.Mcnd

structure Params where
  nN : ℕ  -- number of nodes
  nA : ℕ  -- number of arcs
  nK : ℕ  -- number of commodities
  tail : Fin nA → Fin nN  -- the arc a goes from tail a ...
  head : Fin nA → Fin nN  -- ... to head a
  c : Fin nA → ℝ  -- cost per unit of flow on the arc
  f : Fin nA → ℝ  -- cost of opening the arc
  u : Fin nA → ℝ  -- capacity of the arc
  d : Fin nK → ℝ  -- demand of the commodity
  O : Fin nK → Fin nN  -- origin of the commodity
  D : Fin nK → Fin nN  -- destination of the commodity
  -- Assumptions
  hc_nn : ∀ a, 0 ≤ c a
  hf_nn : ∀ a, 0 ≤ f a
  hu_nn : ∀ a, 0 ≤ u a
  hd_pos : ∀ k, 0 < d k
  hOD : ∀ k, O k ≠ D k
  hloop : ∀ a, tail a ≠ head a
  harc_inj : ∀ a b, tail a = tail b → head a = head b → a = b

structure Vars (p : Params) where
  x : Fin p.nA → Fin p.nK → ℝ  -- flow of commodity k on arc a
  y : Fin p.nA → ℤ  -- 1 if arc a is open

/-- Flow of commodity `k` leaving node `i`. -/
def outflow (p : Params) (v : Vars p) (i : Fin p.nN) (k : Fin p.nK) : ℝ :=
  ∑ a ∈ univ.filter (fun a => p.tail a = i), v.x a k

/-- Flow of commodity `k` entering node `i`. -/
def inflow (p : Params) (v : Vars p) (i : Fin p.nN) (k : Fin p.nK) : ℝ :=
  ∑ a ∈ univ.filter (fun a => p.head a = i), v.x a k

/-- Net supply of commodity `k` at node `i`: `d k` at its origin, `-d k` at its destination. -/
def supply (p : Params) (i : Fin p.nN) (k : Fin p.nK) : ℝ :=
  if i = p.O k then p.d k else if i = p.D k then -p.d k else 0

structure Feasible (p : Params) (v : Vars p) : Prop where
  hx_nn : ∀ (a : Fin p.nA) (k : Fin p.nK), 0 ≤ v.x a k
  hy_bin : ∀ a : Fin p.nA, v.y a = 0 ∨ v.y a = 1
  -- flow conservation of every commodity at every node (net flow)
  hflow : ∀ (i : Fin p.nN) (k : Fin p.nK), outflow p v i k - inflow p v i k = supply p i k
  -- an arc carries at most its capacity, and only if it is open (aggregated over commodities)
  hcap : ∀ a : Fin p.nA, ∑ k : Fin p.nK, v.x a k ≤ p.u a * (v.y a : ℝ)

-- Minimize the routing costs plus the opening costs
def obj (p : Params) (v : Vars p) : ℝ :=
  ∑ a : Fin p.nA, ∑ k : Fin p.nK, p.c a * v.x a k + ∑ a : Fin p.nA, p.f a * (v.y a : ℝ)

def formulation : MILPFormulation where
  Params   := Params
  Vars     := Vars
  feasible := Feasible
  obj      := obj

end EvoCut.Mcnd
