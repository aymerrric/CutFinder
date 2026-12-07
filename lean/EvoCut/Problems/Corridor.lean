import EvoCut.Common
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Basic

/-!
# Wildlife corridor design, single-commodity flow connectivity: `src/models/corridor.py`,
`create_model(nodes, edges, reserves, cost, utility, budget)`

Written by hand from the Python model, constraint by constraint (30 Nov 2026). Python → Lean:

| Python                                      | Lean                                                 |
|---------------------------------------------|------------------------------------------------------|
| `nodes` (cells, `0..n-1` on our data)       | `Fin p.n`: the cell `i` is the index `i`             |
| `edges`, a list of pairs `(i, j)`           | `Fin p.m`: the edge `edges[e]` joins `p.eu e`, `p.ev e` |
| `arcs` = `edges` then the reversed edges    | `Fin p.m × Bool`: `(e, false)` is `eu e → ev e`,     |
|                                             | `(e, true)` is `ev e → eu e` (`tail`, `head`)        |
| `reserves`, `root = reserves[0]`            | `p.reserve : Fin p.nR → Fin p.n`, `root p`           |
| `cost[i]`, `utility[i]`, `budget`           | `p.cost i`, `p.utility i`, `p.budget : ℝ`            |
| `n = len(nodes)`                            | `p.n`                                                |
| `x[i]` binary                               | `v.x i : ℤ`, with `hx_bin`                           |
| `f[i, j]` continuous `>= 0`, on the arcs    | `v.f a : ℝ` for the arc `a`, with `hf_nn`            |
| `y` continuous `>= 0` (source → root)       | `v.y : ℝ`, with `hy_nn`                              |
| `budget`, `reserve`, `source`, `arc`,       | `hbudget`, `hreserve`, `hsource`, `harc`, `hbalance` |
| `balance`                                   |                                                      |

Python maximizes the utility of the bought cells by MINIMIZING its negation; `obj` is that
negation, as in the model.

Assumptions on the data (`proving/problems.py` checks them on our instances): the cells are
`0..n-1`, at least two cells, at least two different reserves, no edge is a loop, and no two edges join the same two cells in
either order (Python indexes `f` by the arc), costs and utilities are not negative.
-/

open BigOperators Finset

namespace EvoCut.Corridor

structure Params where
  n : ℕ  -- number of cells
  m : ℕ  -- number of edges
  eu : Fin m → Fin n  -- the edge e joins eu e ...
  ev : Fin m → Fin n  -- ... and ev e
  nR : ℕ  -- number of reserves
  reserve : Fin nR → Fin n  -- the reserves, in the order of the Python list
  cost : Fin n → ℝ  -- price of a cell
  utility : Fin n → ℝ  -- utility of a cell
  budget : ℝ
  -- Assumptions
  hn2 : 2 ≤ n  -- a single cell is no corridor (user, 7 Dec 2026)
  hnR : 0 < nR
  hR2 : ∃ r r', reserve r ≠ reserve r'  -- one reserve has nothing to connect (user, 7 Dec 2026)
  hloop : ∀ e, eu e ≠ ev e
  hedge_inj : ∀ e e', (eu e = eu e' ∧ ev e = ev e') ∨ (eu e = ev e' ∧ ev e = eu e') → e = e'
  hcost_nn : ∀ i, 0 ≤ cost i
  hutility_nn : ∀ i, 0 ≤ utility i

/-- The first reserve, where the source sends its flow (`reserves[0]` in Python). -/
def root (p : Params) : Fin p.n := p.reserve ⟨0, p.hnR⟩

/-- The arcs: both directions of every edge. -/
abbrev Arc (p : Params) : Type := Fin p.m × Bool

/-- The cell an arc leaves: `(e, false)` goes from `eu e` to `ev e`, `(e, true)` back. -/
def tail (p : Params) (a : Arc p) : Fin p.n := if a.2 then p.ev a.1 else p.eu a.1

/-- The cell an arc enters. -/
def head (p : Params) (a : Arc p) : Fin p.n := if a.2 then p.eu a.1 else p.ev a.1

structure Vars (p : Params) where
  x : Fin p.n → ℤ  -- 1 if cell i is bought
  f : Arc p → ℝ  -- flow on the arc
  y : ℝ  -- flow from the source into the root

structure Feasible (p : Params) (v : Vars p) : Prop where
  hx_bin : ∀ i : Fin p.n, v.x i = 0 ∨ v.x i = 1
  hf_nn : ∀ a : Arc p, 0 ≤ v.f a
  hy_nn : 0 ≤ v.y
  -- the bought cells fit in the budget
  hbudget : ∑ i : Fin p.n, p.cost i * (v.x i : ℝ) ≤ p.budget
  -- every reserve is bought
  hreserve : ∀ r : Fin p.nR, v.x (p.reserve r) = 1
  -- the source sends one unit per bought cell
  hsource : v.y = ∑ i : Fin p.n, (v.x i : ℝ)
  -- flow only into bought cells
  harc : ∀ a : Arc p, v.f a ≤ (p.n : ℝ) * (v.x (head p a) : ℝ)
  -- every bought cell keeps one unit: inflow (+ y at the root) = x + outflow
  hbalance : ∀ j : Fin p.n,
    (∑ a ∈ univ.filter (fun a : Arc p => head p a = j), v.f a) + (if j = root p then v.y else 0) =
      (v.x j : ℝ) + ∑ a ∈ univ.filter (fun a : Arc p => tail p a = j), v.f a

-- Minimize minus the utility of the bought cells
def obj (p : Params) (v : Vars p) : ℝ :=
  -∑ i : Fin p.n, p.utility i * (v.x i : ℝ)

def formulation : MILPFormulation where
  Params   := Params
  Vars     := Vars
  feasible := Feasible
  obj      := obj

end EvoCut.Corridor
