/- LIBRARY LABELS
name:       cwlp_qwen3-coder-30b_epervier_20261122_200016_sonnet_agent
claim:      valid
problem:    cwlp
python:     cwlp_qwen3-coder-30b_epervier_20261122_200016_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This hybrid cut combines the core insight from Parent 1 that at least a minimum number of warehouses must be open to serve all demand, with a controlled lifting technique from Parent 2 that considers capacity distribution. The cut maintains the fundamental validity of requiring at least k_min warehouses to cover demand, while incorporating a conservative lifting term that strengthens the bound wit...
families:   minimum number of warehouses; total capacity covers demand
labels:     minimum number of open facilities by capacity (cardinality cover bound on sum y); facility cover by sorted capacities; lifted capacity-weighted bound on sum y; aggregate demand-capacity covering
techniques: binary y makes sum of y equal the cardinality of the open set S; total demand equals sum over warehouses of assigned demand because each customer is assigned exactly once; capacity constraints bound assigned demand by u_j y_j, so total demand is at most the capacity sum over open set S; capacity sum over any k-subset is at most the sum of the k largest capacities; exchange argument on multisets: submultiset of a sorted list of size k has sum at most the take-k prefix sum; positive total demand forces at least one open warehouse; Nat.find minimality gives min_needed at most |S|; lifting term is nonpositive since y-1 <= 0 and u >= 0 with nonnegative denominator, so the lifted cut follows from the base bound
summary:    The cut states sum y is at least min_needed, the least number of largest capacities whose sum covers total demand, plus a lifted version subtracting a nonpositive capacity-weighted term 0.3*sum((y_j-1)u_j/(sum u + nJ)). The proof shows the open set S has capacity at least total demand, bounds that by the sorted top-|S| capacity sum via a multiset exchange lemma, concludes min_needed <= |S| = sum y, and gets the lifted cut because the added term is nonpositive.
lines:      159 (proof part 129)
prover:     sonnet agent   source: cwlp_qwen3-coder-30b_epervier_20261122_200016_sonnet_agent   added: 2026-11-30
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma key_take (l : List ℝ) (hs : l.Pairwise (· ≥ ·))
  lemma sum_le_sorted (p : Params) (S : Finset (Fin p.nJ))
  lemma base_valid (p : Params) (v : Vars p) (h : Feasible p v)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Cwlp

open BigOperators Finset

namespace EvoCut.Cwlp.CutProof

/-- Sum of all customer demands. -/
noncomputable def totalDemand (p : Params) : ℝ := ∑ i : Fin p.nI, p.d i

/-- Warehouse capacities sorted in decreasing order. -/
noncomputable def sortedCaps (p : Params) : List ℝ :=
  by classical exact (List.ofFn p.u).mergeSort (fun a b => decide (b ≤ a))

/-- `min_needed`: the number of largest capacities needed to reach the total demand (all warehouses if never reached). -/
noncomputable def minNeeded (p : Params) : ℕ :=
  by
    classical
    exact if h : ∃ k : ℕ, 1 ≤ k ∧ k ≤ p.nJ ∧ totalDemand p ≤ ((sortedCaps p).take k).sum
      then Nat.find h else p.nJ

/-- The hybrid cut: base constraint `sum y ≥ min_needed` and, if the capacity sum is positive, the lifted constraint. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ((minNeeded p : ℕ) : ℝ) ≤ ∑ j : Fin p.nJ, (v.y j : ℝ) ∧
  (0 < ∑ j : Fin p.nJ, p.u j →
    ((minNeeded p : ℕ) : ℝ) + 0.3 *
      (∑ j ∈ (Finset.univ.filter (fun j : Fin p.nJ => 0 < p.u j)),
        (((v.y j : ℝ) - 1) * p.u j / ((∑ j' : Fin p.nJ, p.u j') + (p.nJ : ℝ))))
      ≤ ∑ j : Fin p.nJ, (v.y j : ℝ))

private lemma key_take (l : List ℝ) (hs : l.Pairwise (· ≥ ·)) :
    ∀ (m : Multiset ℝ) (k : ℕ), m ≤ (l : Multiset ℝ) → Multiset.card m = k →
      m.sum ≤ (l.take k).sum := by
  induction l with
  | nil =>
    intro m k hm hk
    have : m = 0 := by simpa using hm
    subst this
    simp at hk
    subst hk
    simp
  | cons a t ih =>
    intro m k hm hk
    rw [List.pairwise_cons] at hs
    cases k with
    | zero =>
      have : m = 0 := Multiset.card_eq_zero.mp hk
      subst this
      simp
    | succ k' =>
      by_cases ha : a ∈ m
      · obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem ha
        have hm' : m' ≤ (t : Multiset ℝ) := by
          have : a ::ₘ m' ≤ a ::ₘ (t : Multiset ℝ) := hm
          exact (Multiset.cons_le_cons_iff a).mp this
        have hk' : Multiset.card m' = k' := by simpa using hk
        have := ih hs.2 m' k' hm' hk'
        simp only [List.take_succ_cons, List.sum_cons, Multiset.sum_cons]
        linarith
      · have hmt : m ≤ (t : Multiset ℝ) := (Multiset.le_cons_of_notMem ha).mp hm
        have hpos : 0 < Multiset.card m := by omega
        obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
        have hbt : b ∈ t := by
          have := Multiset.mem_of_le hmt hb
          simpa using this
        have hba : b ≤ a := hs.1 b hbt
        obtain ⟨m', hm'eq⟩ := Multiset.exists_cons_of_mem hb
        have hm'le : m' ≤ (t : Multiset ℝ) := by
          refine le_trans ?_ hmt
          rw [hm'eq]
          exact Multiset.le_cons_self _ _
        have hk' : Multiset.card m' = k' := by
          rw [hm'eq] at hk; simpa using hk
        have := ih hs.2 m' k' hm'le hk'
        rw [hm'eq]
        simp only [List.take_succ_cons, List.sum_cons, Multiset.sum_cons]
        linarith

private lemma sum_le_sorted (p : Params) (S : Finset (Fin p.nJ)) :
    ∑ j ∈ S, p.u j ≤ ((sortedCaps p).take S.card).sum := by
  classical
  have hperm : (sortedCaps p).Perm (List.ofFn p.u) := by
    unfold sortedCaps
    exact List.mergeSort_perm _ _
  have hsorted : (sortedCaps p).Pairwise (· ≥ ·) := by
    unfold sortedCaps
    have := List.pairwise_mergeSort (le := fun a b : ℝ => decide (b ≤ a))
      (fun a b c hab hbc => by simp at *; exact le_trans hbc hab)
      (fun a b => by simp; exact le_total _ _) (List.ofFn p.u)
    simpa using this
  have hmle : S.val.map p.u ≤ ((sortedCaps p : List ℝ) : Multiset ℝ) := by
    rw [Multiset.coe_eq_coe.mpr hperm, ← Fin.univ_val_map]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ S))
  have := key_take (sortedCaps p) hsorted (S.val.map p.u) S.card hmle (by simp)
  exact this

private lemma base_valid (p : Params) (v : Vars p) (h : Feasible p v) :
    ((minNeeded p : ℕ) : ℝ) ≤ ∑ j : Fin p.nJ, (v.y j : ℝ) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin p.nJ), S = Finset.univ.filter (fun j => v.y j = 1) :=
    ⟨_, rfl⟩
  have hysum : ∑ j : Fin p.nJ, (v.y j : ℝ) = (S.card : ℝ) := by
    have : ∀ j, (v.y j : ℝ) = if v.y j = 1 then 1 else 0 := by
      intro j
      rcases h.hy_bin j with hj | hj <;> simp [hj]
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_boole, hS]
  have hD : totalDemand p ≤ ∑ j ∈ S, p.u j := by
    have h1 : totalDemand p = ∑ j : Fin p.nJ, ∑ i : Fin p.nI, p.d i * (v.x i j : ℝ) := by
      unfold totalDemand
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.mul_sum]
      have : ∑ j : Fin p.nJ, (v.x i j : ℝ) = 1 := by
        exact_mod_cast h.hassign i
      rw [this, mul_one]
    rw [h1]
    calc _ ≤ ∑ j : Fin p.nJ, p.u j * (v.y j : ℝ) := Finset.sum_le_sum (fun j _ => h.hcap j)
      _ = ∑ j ∈ S, p.u j := by
        rw [hS, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rcases h.hy_bin j with hj | hj <;> simp [hj]
  have hDpos : 0 < totalDemand p := by
    unfold totalDemand
    haveI : Nonempty (Fin p.nI) := ⟨⟨0, p.hnI⟩⟩
    exact Finset.sum_pos (fun i _ => p.hd_pos i) Finset.univ_nonempty
  have hk1 : 1 ≤ S.card := by
    by_contra hc
    have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [this] at hD
    simp at hD
    linarith
  have hkn : S.card ≤ p.nJ := by
    simpa using Finset.card_le_univ S
  have hbound := sum_le_sorted p S
  have hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ p.nJ ∧ totalDemand p ≤ ((sortedCaps p).take k).sum :=
    ⟨S.card, hk1, hkn, le_trans hD hbound⟩
  have hmin : minNeeded p ≤ S.card := by
    unfold minNeeded
    rw [dif_pos hex]
    exact Nat.find_min' hex ⟨hk1, hkn, le_trans hD hbound⟩
  rw [hysum]
  exact_mod_cast hmin

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hb := base_valid p v h
  refine ⟨hb, fun hU => ?_⟩
  have hden : 0 ≤ (∑ j' : Fin p.nJ, p.u j') + (p.nJ : ℝ) := by
    have : 0 ≤ ∑ j' : Fin p.nJ, p.u j' := Finset.sum_nonneg (fun j _ => p.hu_nn j)
    positivity
  have hL : (∑ j ∈ (Finset.univ.filter (fun j : Fin p.nJ => 0 < p.u j)),
      (((v.y j : ℝ) - 1) * p.u j / ((∑ j' : Fin p.nJ, p.u j') + (p.nJ : ℝ)))) ≤ 0 := by
    refine Finset.sum_nonpos (fun j _ => ?_)
    have hy1 : (v.y j : ℝ) - 1 ≤ 0 := by
      rcases h.hy_bin j with hj | hj <;> simp [hj]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hy1 (p.hu_nn j)) hden
  linarith

end EvoCut.Cwlp.CutProof
