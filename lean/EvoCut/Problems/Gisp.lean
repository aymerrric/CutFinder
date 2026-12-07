import EvoCut.Common
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Basic

/-!
# GISP, generalized independent set: `src/models/gisp.py`,
`create_model(nodes, permanent, removable, weight, cost)`

Written by hand from the Python model, constraint by constraint (30 Nov 2026). Python → Lean:

| Python                                    | Lean                                                  |
|-------------------------------------------|-------------------------------------------------------|
| `nodes` (`0..n-1` on our data)            | `Fin p.n`: the node `i` is the index `i`              |
| `permanent`, a list of pairs `(i, j)`     | `Fin p.nP`: the edge `permanent[e]` joins             |
|                                           | `p.pu e` and `p.pv e`                                 |
| `removable`, a list of pairs `(i, j)`     | `Fin p.nR`: the edge `removable[e]` joins             |
|                                           | `p.ru e` and `p.rv e`                                 |
| `weight`, `cost`                          | `p.weight`, `p.cost : ℝ`                              |
| `x[i]` binary                             | `v.x i : ℤ`, with `hx_bin`                            |
| `y[i, j]` binary, on the removable edges  | `v.y e : ℤ` for the removable edge `e`, with `hy_bin` |
| constraints `permanent`, `removable`      | `hperm`, `hrem`                                       |

Python maximizes `weight * (chosen nodes) - cost * (removed edges)` by MINIMIZING its negation;
`obj` is that negation, as in the model.

Assumptions on the data (`proving/problems.py` checks them on our instances): the nodes are
`0..n-1`, every edge is a pair `i < j`, two removable edges never join the same pair (Python
indexes `y` by the pair), and `weight` and `cost` are not negative.
-/

open BigOperators Finset

namespace EvoCut.Gisp

structure Params where
  n : ℕ  -- number of nodes
  nP : ℕ  -- number of permanent edges
  nR : ℕ  -- number of removable edges
  pu : Fin nP → Fin n  -- the permanent edge e joins pu e ...
  pv : Fin nP → Fin n  -- ... and pv e
  ru : Fin nR → Fin n  -- the removable edge e joins ru e ...
  rv : Fin nR → Fin n  -- ... and rv e
  weight : ℝ  -- gain of a chosen node
  cost : ℝ  -- cost of a removed edge
  -- Assumptions
  hP_lt : ∀ e, pu e < pv e
  hR_lt : ∀ e, ru e < rv e
  hR_inj : ∀ e e', ru e = ru e' → rv e = rv e' → e = e'
  hweight_nn : 0 ≤ weight
  hcost_nn : 0 ≤ cost

structure Vars (p : Params) where
  x : Fin p.n → ℤ  -- 1 if node i is chosen
  y : Fin p.nR → ℤ  -- 1 if the removable edge e is removed

structure Feasible (p : Params) (v : Vars p) : Prop where
  hx_bin : ∀ i : Fin p.n, v.x i = 0 ∨ v.x i = 1
  hy_bin : ∀ e : Fin p.nR, v.y e = 0 ∨ v.y e = 1
  -- two chosen nodes are never joined by a permanent edge
  hperm : ∀ e : Fin p.nP, v.x (p.pu e) + v.x (p.pv e) ≤ 1
  -- two chosen nodes joined by a removable edge: the edge is removed
  hrem : ∀ e : Fin p.nR, v.x (p.ru e) + v.x (p.rv e) - v.y e ≤ 1

-- Minimize -weight * (chosen nodes) + cost * (removed edges)
def obj (p : Params) (v : Vars p) : ℝ :=
  -p.weight * ∑ i : Fin p.n, (v.x i : ℝ) + p.cost * ∑ e : Fin p.nR, (v.y e : ℝ)

def formulation : MILPFormulation where
  Params   := Params
  Vars     := Vars
  feasible := Feasible
  obj      := obj

end EvoCut.Gisp
