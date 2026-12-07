import EvoCut.Common
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Basic

/-!
# IMO 2025 Problem 6 as a MILP, tiles as vertical strips: `src/models/imo6.py`, `create_model(N)`

Written by hand from the Python model, constraint by constraint (30 Nov 2026). Python → Lean:

| Python                                        | Lean                                               |
|-----------------------------------------------|----------------------------------------------------|
| rows and columns `1..N`                       | `Fin p.N`: row (column) `i` is the index `i - 1`   |
| strips `I = [(a, b), 1 <= a <= b <= N]`       | pairs `a b : Fin p.N` with `a ≤ b` (`a - 1`, `b - 1`) |
| `h[i, j]` binary                              | `v.h i j : ℤ`, with `hh_bin`                       |
| `x[a, b, i]`, `s[a, b, i]`, `t[a, b, i]`      | `v.x a b i`, `v.s a b i`, `v.t a b i : ℤ`, binary  |
| binary                                        | when `a ≤ b` (`hx_bin`, `hs_bin`, `ht_bin`)        |
| `row_hole`, `column_hole`, `cover`            | `hrow`, `hcol`, `hcover`                           |
| `top_flow`, `mid_flow`, `bottom_flow`         | `htop`, `hmid`, `hbottom`                          |
| the objective `s.sum()`                       | `obj`: the sum of `s a b i` over the strips        |

`x`, `s`, `t` exist only on the strips (`a ≤ b`) in Python. Here they are functions of every
pair; for `a > b` their value is free, appears in no constraint and not in the objective, so the
feasible sets correspond (as `y` outside `Pair` in Jssp.lean).

The answer of the olympiad problem is the minimum of `obj` for `N = 2025`: `2112 = N + 2√N - 3`.
A cut stating a lower bound on the number of tiles is valid only if that bound holds for EVERY
`N ≥ 2` (`hN2`, the only assumption on `N`).
-/

open BigOperators Finset

namespace EvoCut.Imo6

structure Params where
  N : ℕ  -- the grid is N x N
  -- Assumptions
  hN : 0 < N
  hN2 : 2 ≤ N  -- a 1 x 1 grid is one hole and nothing to tile (user, 7 Dec 2026); hN kept for older proofs

/-- The first row (row 1 in Python). -/
def first (p : Params) : Fin p.N := ⟨0, p.hN⟩

/-- The last row (row N in Python). -/
def last (p : Params) : Fin p.N := ⟨p.N - 1, by have := p.hN; omega⟩

structure Vars (p : Params) where
  h : Fin p.N → Fin p.N → ℤ  -- 1 if cell (i, j) is the hole of row i and of column j
  x : Fin p.N → Fin p.N → Fin p.N → ℤ  -- x a b i: on row i, columns a..b are covered by one tile
  s : Fin p.N → Fin p.N → Fin p.N → ℤ  -- s a b i: a tile of columns a..b starts at row i
  t : Fin p.N → Fin p.N → Fin p.N → ℤ  -- t a b i: a tile of columns a..b ends at row i

structure Feasible (p : Params) (v : Vars p) : Prop where
  hh_bin : ∀ i j : Fin p.N, v.h i j = 0 ∨ v.h i j = 1
  hx_bin : ∀ a b i : Fin p.N, a ≤ b → v.x a b i = 0 ∨ v.x a b i = 1
  hs_bin : ∀ a b i : Fin p.N, a ≤ b → v.s a b i = 0 ∨ v.s a b i = 1
  ht_bin : ∀ a b i : Fin p.N, a ≤ b → v.t a b i = 0 ∨ v.t a b i = 1
  -- one hole per row and per column
  hrow : ∀ i : Fin p.N, ∑ j : Fin p.N, v.h i j = 1
  hcol : ∀ j : Fin p.N, ∑ i : Fin p.N, v.h i j = 1
  -- cell (i, j) is covered by exactly one active strip containing column j, or it is the hole
  hcover : ∀ i j : Fin p.N,
    (∑ ab ∈ univ.filter (fun ab : Fin p.N × Fin p.N => ab.1 ≤ j ∧ j ≤ ab.2), v.x ab.1 ab.2 i)
      + v.h i j = 1
  -- a strip active on the first row starts there
  htop : ∀ a b : Fin p.N, a ≤ b → v.x a b (first p) - v.s a b (first p) = 0
  -- from a row to the next: active = active before + started - ended before
  hmid : ∀ (a b i : Fin p.N) (hi : 0 < i.val), a ≤ b →
    v.x a b i - v.x a b ⟨i.val - 1, by omega⟩ - v.s a b i + v.t a b ⟨i.val - 1, by omega⟩ = 0
  -- a strip active on the last row ends there
  hbottom : ∀ a b : Fin p.N, a ≤ b → v.x a b (last p) - v.t a b (last p) = 0

-- Minimize the number of tiles: the number of starts over the strips
def obj (p : Params) (v : Vars p) : ℝ :=
  ∑ ab ∈ univ.filter (fun ab : Fin p.N × Fin p.N => ab.1 ≤ ab.2), ∑ i : Fin p.N, (v.s ab.1 ab.2 i : ℝ)

def formulation : MILPFormulation where
  Params   := Params
  Vars     := Vars
  feasible := Feasible
  obj      := obj

end EvoCut.Imo6
