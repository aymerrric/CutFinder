/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b-sample_jabiru_20261122_132542_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b-sample_jabiru_20261122_132542_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The proposed cut is a combinatorial Benders cut derived from the MTZ formulation that strengthens the linear relaxation by eliminating fractional solutions that would otherwise allow subtours. It leverages the fact that in any valid TSP tour, if a subset S of cities is such that the number of edges leaving S is less than the size of S, then S must be part of a larger subtour. By adding a cut that ...
families:   2-cycle elimination
labels:     2-cycle elimination; MTZ-based 2-cycle (anti-parallel arc) inequality on non-depot cities; degree-2 subtour elimination on node pairs
techniques: MTZ position constraints for arc (i,j) and arc (j,i) both apply to non-depot cities; MTZ positions strictly increase along an used arc; binary arc variables split into four cases on x[i,j] and x[j,i]; if x[i,j]=1 then u_j >= u_i + 1, and if x[j,i]=1 then u_i >= u_j + 1; both arcs used gives contradictory position inequalities; case analysis on binaries closed by linear arithmetic (omega)
summary:    The cut states that for any two distinct non-depot cities i<j, the arcs i->j and j->i cannot both be used, so x[i,j] + x[j,i] <= 1. The proof instantiates the MTZ constraints for both arc directions, case-splits on the binary values of the two variables, and in the case where both equal 1 the two MTZ inequalities give contradictory position orderings, while the other cases hold trivially.
lines:      25 (proof part 14)
prover:     sonnet agent   source: tsp_qwen3-coder-30b-sample_jabiru_20261122_132542_sonnet_agent   added: 2026-12-05
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The cut: for every pair of non-depot cities i < j, x[i,j] + x[j,i] ≤ 1. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ i j : Fin p.n, i < j → i ≠ depot p → j ≠ depot p → v.x i j + v.x j i ≤ 1

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hv i j hij hi hj
  have hv' : Feasible p v := hv
  have h1 := hv'.hmtz i j hi hj (ne_of_lt hij)
  have h2 := hv'.hmtz j i hj hi (ne_of_gt hij)
  have b1 := hv'.hx_bin i j
  have b2 := hv'.hx_bin j i
  rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2
  · omega
  · omega
  · omega
  · rw [b1] at h1
    rw [b2] at h2
    omega
