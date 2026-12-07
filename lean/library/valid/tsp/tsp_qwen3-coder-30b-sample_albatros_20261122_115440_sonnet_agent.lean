/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b-sample_albatros_20261122_115440_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b-sample_albatros_20261122_115440_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The proposed cut is a combinatorial cut derived from the structure of the MTZ formulation that strengthens the linear relaxation by eliminating certain fractional solutions that respect the degree constraints but violate the subtour elimination. Specifically, it leverages the fact that for any subset S of cities not containing the depot (city 1), there must be at least 2 edges crossing from S to i...
families:   2-cycle elimination
labels:     2-cycle elimination; pair cut on non-depot cities; subtour elimination of size 2; MTZ-derived arc exclusion
techniques: binary variables with sum above 1 force both to equal 1; proof by contradiction assuming x[a,b] + x[b,a] > 1; non-depot cities have index at least 1 so differ from the depot; MTZ constraint for arc (a,b) with x[a,b]=1 gives u_b >= u_a + 1; MTZ constraint for arc (b,a) with x[b,a]=1 gives u_a >= u_b + 1; MTZ positions strictly increase along both directions of the 2-cycle, which is contradictory; linear arithmetic (omega) closes the contradiction after substituting x values
summary:    The cut says that for any two distinct non-depot cities, at most one of the arcs i->j and j->i can be used, which eliminates 2-cycles not through the depot. The proof assumes both arcs are selected (by binarity), instantiates the MTZ constraint in both directions to get u_b ≥ u_a + 1 and u_a ≥ u_b + 1, and derives a contradiction by linear arithmetic.
lines:      34 (proof part 23)
prover:     sonnet agent   source: tsp_qwen3-coder-30b-sample_albatros_20261122_115440_sonnet_agent   added: 2026-12-05
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Pair cut: for non-depot cities i < j (Python 2 ≤ i < j ≤ n, Lean indices a, b with 1 ≤ a < b), x[i,j] + x[j,i] ≤ 1. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ a b : Fin p.n, 1 ≤ a.val → a.val < b.val → v.x a b + v.x b a ≤ 1

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h a b ha hab
  have hbin1 := h.hx_bin a b
  have hbin2 := h.hx_bin b a
  by_contra hcon
  have hxij : v.x a b = 1 := by omega
  have hxji : v.x b a = 1 := by omega
  have hne : a ≠ b := ne_of_lt (Fin.lt_def.mpr hab)
  have hA : a ≠ depot p := by
    intro e
    have : a.val = 0 := by rw [e]; rfl
    omega
  have hB : b ≠ depot p := by
    intro e
    have : b.val = 0 := by rw [e]; rfl
    omega
  have h1 := h.hmtz a b hA hB hne
  have h2 := h.hmtz b a hB hA hne.symm
  rw [hxij] at h1
  rw [hxji] at h2
  omega

end EvoCut.Tsp.CutProof
