/- LIBRARY LABELS
name:       cwlp_qwen3-coder-30b_lieu_20261110_233248_sonnet_agent
claim:      valid
problem:    cwlp
python:     cwlp_qwen3-coder-30b_lieu_20261110_233248_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut combines the best aspects of both parents by creating a novel lifting mechanism that uses a dynamic threshold based on the demand-capacity gap, rather than a fixed minimum warehouse requirement. It introduces a constraint that not only enforces the minimum warehouse opening but also creates a stronger capacity utilization bound by considering the slack between total demand and the capacit...
families:   minimum number of warehouses; total capacity covers demand
labels:     minimum number of open warehouses (cardinality cover bound); dynamic capacity cut; capacity cover by k largest warehouses; aggregate demand-capacity inequality
techniques: binary y equals indicator of open set, so sum of y equals cardinality of the open set; sum of u_j y_j over binaries equals capacity sum over the open set; assignment equalities make total served demand equal total demand; capacity constraints summed over warehouses give total demand <= open capacity; positive total demand forces at least one open warehouse; open set is a witness for kOK, so sInf bound gives k_min <= number open; gap (total capacity minus total demand) is nonnegative since open capacity is a subset sum of nonnegative capacities; product of two nonnegative terms (open count minus k_min, gap) closes the linear arithmetic
summary:    The cut states that at least k_min warehouses are open and that served demand is bounded by open capacity plus (number open minus k_min) times the slack between total capacity and total demand. The proof takes the open set as a witness for the cover predicate to get k_min <= #open, then shows demand <= open capacity from the capacity constraints, and adds the nonnegative product (#open - k_min) * gap to conclude by linarith.
lines:      77 (proof part 52)
prover:     sonnet agent   source: cwlp_qwen3-coder-30b_lieu_20261110_233248_sonnet_agent   added: 2026-12-01
lemmas:
  def kOK (p : Params) (k : ℕ) : Prop
  def gapVal (p : Params) : ℝ := (∑ j : Fin p.nJ, p.u j) - ∑ i : Fin p.nI, p.d i
  def Cut (p : Params) (v : Vars p) : Prop
  lemma sum_y_eq (p : Params) (v : Vars p) (hy : ∀ j, v.y j = 0 ∨ v.y j = 1)
  lemma sum_uy_eq (p : Params) (v : Vars p) (hy : ∀ j, v.y j = 0 ∨ v.y j = 1)
  lemma dtot_le (p : Params) (v : Vars p) (h : Feasible p v)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Cwlp

open BigOperators Finset

namespace EvoCut.Cwlp.CutProof

/-- Predicate: `k` is between 1 and `nJ`, and some set of `k` warehouses has total capacity at least the total demand. -/
def kOK (p : Params) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ p.nJ ∧ ∃ S : Finset (Fin p.nJ), S.card = k ∧ (∑ i : Fin p.nI, p.d i) ≤ ∑ j ∈ S, p.u j

/-- `k_min`: the smallest `k ≥ 1` such that the `k` largest capacities cover the total demand. -/
noncomputable def kMin (p : Params) : ℕ := sInf {k : ℕ | kOK p k}

/-- Total capacity minus total demand. -/
def gapVal (p : Params) : ℝ := (∑ j : Fin p.nJ, p.u j) - ∑ i : Fin p.nI, p.d i

/-- The cut: at least `k_min` open warehouses, and the dynamic capacity cut (only added when `k_min` exists, as in Python's `next`). -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∃ k, kOK p k) →
    ((kMin p : ℝ) ≤ ∑ j : Fin p.nJ, (v.y j : ℝ)) ∧
    (∑ i : Fin p.nI, ∑ j : Fin p.nJ, p.d i * (v.x i j : ℝ) ≤
      ∑ j : Fin p.nJ, p.u j * (v.y j : ℝ) +
        ((∑ j : Fin p.nJ, (v.y j : ℝ)) - (kMin p : ℝ)) * gapVal p)

private lemma sum_y_eq (p : Params) (v : Vars p) (hy : ∀ j, v.y j = 0 ∨ v.y j = 1) :
    (∑ j : Fin p.nJ, (v.y j : ℝ)) = ((univ.filter (fun j : Fin p.nJ => v.y j = 1)).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases hy j with h | h <;> simp [h]

private lemma sum_uy_eq (p : Params) (v : Vars p) (hy : ∀ j, v.y j = 0 ∨ v.y j = 1) :
    (∑ j : Fin p.nJ, p.u j * (v.y j : ℝ)) = ∑ j ∈ univ.filter (fun j : Fin p.nJ => v.y j = 1), p.u j := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases hy j with h | h <;> simp [h]

private lemma dtot_le (p : Params) (v : Vars p) (h : Feasible p v) :
    (∑ i : Fin p.nI, ∑ j : Fin p.nJ, p.d i * (v.x i j : ℝ)) = ∑ i : Fin p.nI, p.d i := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h2 : ((∑ j : Fin p.nJ, v.x i j : ℤ) : ℝ) = 1 := by exact_mod_cast h.hassign i
  push_cast at h2
  rw [← Finset.mul_sum, h2, mul_one]

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hF : Feasible p v := h
  intro _
  set O := univ.filter (fun j : Fin p.nJ => v.y j = 1) with hO
  have hLHS : (∑ i : Fin p.nI, ∑ j : Fin p.nJ, p.d i * (v.x i j : ℝ))
      ≤ ∑ j : Fin p.nJ, p.u j * (v.y j : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun j _ => hF.hcap j)
  have hD : (∑ i : Fin p.nI, p.d i) ≤ ∑ j ∈ O, p.u j := by
    rw [← sum_uy_eq p v hF.hy_bin, ← dtot_le p v hF]; exact hLHS
  have hpos : 0 < ∑ i : Fin p.nI, p.d i :=
    Finset.sum_pos (fun i _ => p.hd_pos i) ⟨⟨0, p.hnI⟩, mem_univ _⟩
  have hne : 1 ≤ O.card := by
    rcases Nat.eq_zero_or_pos O.card with h0 | h0
    · rw [Finset.card_eq_zero] at h0
      rw [h0] at hD; simp at hD; linarith
    · exact h0
  have hok : kOK p O.card :=
    ⟨hne, by simpa using Finset.card_le_univ O, O, rfl, hD⟩
  have hk : kMin p ≤ O.card := Nat.sInf_le hok
  have hkR : (kMin p : ℝ) ≤ ∑ j : Fin p.nJ, (v.y j : ℝ) := by
    rw [sum_y_eq p v hF.hy_bin]; exact_mod_cast hk
  have hgap : 0 ≤ gapVal p := by
    unfold gapVal
    have : ∑ j ∈ O, p.u j ≤ ∑ j : Fin p.nJ, p.u j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => p.hu_nn j)
    linarith
  refine ⟨hkR, ?_⟩
  have := mul_nonneg (sub_nonneg.mpr hkR) hgap
  linarith

end EvoCut.Cwlp.CutProof
