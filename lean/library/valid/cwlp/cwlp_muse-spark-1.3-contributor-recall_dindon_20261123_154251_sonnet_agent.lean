/- LIBRARY LABELS
name:       cwlp_muse-spark-1.3-contributor-recall_dindon_20261123_154251_sonnet_agent
claim:      valid
problem:    cwlp
python:     cwlp_muse-spark-1.3-contributor-recall_dindon_20261123_154251_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Sparse strong linking for the k-nearest warehouses: x[i,j]<=y[j] is valid because y[j]=0 forces all x[i,j]=0 by the aggregated capacity while y[j]=1 gives x[i,j]<=1, and keeping it only for the two cheapest warehouses per customer retains the textbook tightening with very few rows. The weak LP sets y[j]=load[j]/u[j]<1 while assigning customers integrally to their cheapest warehouse, violating x<=y...
families:   strong linking
labels:     strong linking x <= y; variable upper bound x[i,j] <= y[j]; assignment-to-open-facility linking for nearest two warehouses
techniques: case split on the binary y[j] being 0 or 1; if y[j] = 1 then x[i,j] <= 1 since x is binary; if y[j] = 0 the capacity constraint forces the sum of demand * x over customers to be at most 0; a single term of a sum of nonnegative terms is bounded by the whole sum (Finset.single_le_sum); positive demand d[i] > 0 and d[i]*x[i,j] <= 0 imply x[i,j] <= 0; cut holds for every warehouse j, so membership in nearestTwo is not needed; cast between integer binaries and real-valued capacity constraint
summary:    The cut states that for each customer, x[i,j] <= y[j] for its two cheapest warehouses (by stable sort on cost). The proof shows the stronger fact that x[i,j] <= y[j] holds for every i and j: if y[j]=1 it follows from x being binary, and if y[j]=0 the capacity constraint with strictly positive demands forces x[i,j]=0.
lines:      43 (proof part 27)
prover:     sonnet agent   source: cwlp_muse-spark-1.3-contributor-recall_dindon_20261123_154251_sonnet_agent   added: 2026-11-30
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma x_le_y (p : Params) (v : Vars p) (h : Feasible p v) (i : Fin p.nI)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Cwlp

open BigOperators Finset

namespace EvoCut.Cwlp.CutProof

open Classical in
/-- The (at most) two cheapest warehouses of customer `i`, by a stable sort on `c i` with ties broken by index, as in Python's `sorted(J, key=...)[:2]`. -/
noncomputable def nearestTwo (p : Params) (i : Fin p.nI) : List (Fin p.nJ) :=
  ((List.finRange p.nJ).insertionSort (fun a b => p.c i a ≤ p.c i b)).take 2

/-- For every customer `i` and each of its two cheapest warehouses `j`, `x[i,j] ≤ y[j]`. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ i : Fin p.nI, ∀ j ∈ nearestTwo p i, v.x i j ≤ v.y j

private lemma x_le_y (p : Params) (v : Vars p) (h : Feasible p v) (i : Fin p.nI)
    (j : Fin p.nJ) : v.x i j ≤ v.y j := by
  rcases h.hy_bin j with hy | hy
  · have hcap := h.hcap j
    rw [hy] at hcap
    have hnn : ∀ k ∈ (univ : Finset (Fin p.nI)), 0 ≤ p.d k * (v.x k j : ℝ) := by
      intro k _
      have : (0 : ℝ) ≤ (v.x k j : ℝ) := by
        rcases h.hx_bin k j with e | e <;> rw [e] <;> norm_num
      exact mul_nonneg (p.hd_pos k).le this
    have hle : p.d i * (v.x i j : ℝ) ≤ ∑ k, p.d k * (v.x k j : ℝ) :=
      Finset.single_le_sum hnn (mem_univ i)
    have h0 : p.d i * (v.x i j : ℝ) ≤ 0 := by simpa using hle.trans hcap
    have hxz : (v.x i j : ℝ) ≤ 0 := by
      by_contra hc
      push_neg at hc
      have := mul_pos (p.hd_pos i) hc
      linarith
    have : v.x i j ≤ 0 := by exact_mod_cast hxz
    omega
  · rcases h.hx_bin i j with e | e <;> omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h i j _
  exact x_le_y p v h i j

end EvoCut.Cwlp.CutProof
