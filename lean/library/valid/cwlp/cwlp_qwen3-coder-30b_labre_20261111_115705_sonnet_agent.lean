/- LIBRARY LABELS
name:       cwlp_qwen3-coder-30b_labre_20261111_115705_sonnet_agent
claim:      valid
problem:    cwlp
python:     cwlp_qwen3-coder-30b_labre_20261111_115705_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This hybrid cut combines the minimum warehouse requirement from both parents with a novel lifting technique that considers demand distribution across warehouses. It maintains the core validity of requiring at least k_min warehouses while introducing a new constraint structure that creates stronger capacity relationships. The cut leverages the k_min calculation from parents but applies it in a way ...
families:   minimum number of warehouses; model rows repeated; strong linking; total capacity covers demand
labels:     minimum number of open facilities by capacity cover (k_min); repeated assignment constraints (each customer assigned exactly once); repeated facility capacity constraints x-y linking; demand utilization (average capacity utilization) constraint; cardinality bound on open warehouses
techniques: summing assignment over facilities shows total demand equals total assigned demand across warehouses; capacity constraints summed over warehouses give total demand <= total capacity of open warehouses; open set S = {j : y_j = 1} turns binary sum into cardinality and capacity sum over S; greedy count over capacities sorted in decreasing order is at most the size of any subset whose capacity covers demand; induction on sorted list with exchange lemma removing a chosen element from a sub-permutation; sorted list by mergeSort is pairwise decreasing and a permutation of the capacities; sum of binaries y is at most nJ, so total demand * sum y / nJ <= total demand; case split on nJ = 0 where the sum of y is empty and the bound reduces to positivity of demand
summary:    The cut states that at least k_min warehouses (the fewest largest capacities covering total demand) are open, repeats the assignment and capacity constraints, and requires assigned demand to be at least total demand times the fraction of open warehouses. The proof shows total demand is at most the capacity of the open set, so the greedy k_min on sorted capacities is at most the number of open warehouses via an exchange-based induction, while the utilization inequality follows from total assigned demand equaling total demand and sum y <= nJ.
lines:      137 (proof part 113)
prover:     sonnet agent   source: cwlp_qwen3-coder-30b_labre_20261111_115705_sonnet_agent   added: 2026-12-01
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma exch (a : ℝ) (rest M : List ℝ) (hM : M.Subperm (a :: rest)) (hne : M ≠ [])
  lemma go_le (D : ℝ) : ∀ (L : List ℝ) (cum : ℝ) (M : List ℝ),
  lemma kMin_le (p : Params) (S : Finset (Fin p.nJ)) (hD : (∑ i, p.d i) ≤ ∑ j ∈ S, p.u j)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Cwlp

open BigOperators Finset

namespace EvoCut.Cwlp.CutProof

/-- Greedy count over capacities (already sorted): number taken until the cumulative capacity reaches `D`, or all of them if it never does. -/
noncomputable def kminGo : List ℝ → ℝ → ℝ → ℕ
  | [], _, _ => 0
  | c :: t, cum, D => if cum + c ≥ D then 1 else 1 + kminGo t (cum + c) D

/-- `k_min` as computed in Python: capacities sorted in decreasing order, accumulated until they cover the total demand. -/
noncomputable def kMin (p : Params) : ℕ :=
  kminGo ((List.ofFn p.u).mergeSort (fun a b => decide (b ≤ a))) 0 (∑ i : Fin p.nI, p.d i)

/-- The cut: at least `k_min` open warehouses, the repeated assignment and capacity constraints, and the demand utilization constraint. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ((∑ j : Fin p.nJ, (v.y j : ℝ)) ≥ (kMin p : ℝ)) ∧
  (∀ i : Fin p.nI, ∑ j : Fin p.nJ, v.x i j = 1) ∧
  (∀ j : Fin p.nJ, ∑ i : Fin p.nI, p.d i * (v.x i j : ℝ) ≤ p.u j * (v.y j : ℝ)) ∧
  ((∑ j : Fin p.nJ, ∑ i : Fin p.nI, p.d i * (v.x i j : ℝ)) ≥
    (∑ i : Fin p.nI, p.d i) * (∑ j : Fin p.nJ, (v.y j : ℝ)) / (p.nJ : ℝ))

private lemma exch (a : ℝ) (rest M : List ℝ) (hM : M.Subperm (a :: rest)) (hne : M ≠ []) :
    ∃ m M'', M.Perm (m :: M'') ∧ M''.Subperm rest ∧ (m = a ∨ m ∈ rest) := by
  obtain ⟨l, hl, hs⟩ := hM
  rw [List.sublist_cons_iff] at hs
  rcases hs with hs | ⟨r, rfl, hr⟩
  · cases l with
    | nil => exact absurd (List.perm_nil.mp hl.symm) hne
    | cons m M'' =>
      refine ⟨m, M'', hl.symm, ?_, Or.inr (hs.subset (List.mem_cons_self))⟩
      exact ((List.sublist_cons_self m M'').trans hs).subperm
  · exact ⟨a, r, hl.symm, hr.subperm, Or.inl rfl⟩

private lemma go_le (D : ℝ) : ∀ (L : List ℝ) (cum : ℝ) (M : List ℝ),
    L.Pairwise (· ≥ ·) → M.Subperm L → cum < D → D ≤ cum + M.sum →
    kminGo L cum D ≤ M.length := by
  intro L
  induction L with
  | nil => intro cum M _ _ _ _; simp [kminGo]
  | cons c t ih =>
    intro cum M hP hM hc hD
    have hne : M ≠ [] := by
      rintro rfl
      simp at hD
      linarith
    have hMl : 1 ≤ M.length := List.length_pos_iff.mpr hne
    unfold kminGo
    split_ifs with h
    · exact hMl
    · push_neg at h
      obtain ⟨m, M'', hperm, hsub, hm⟩ := exch c t M hM hne
      have hmc : m ≤ c := by
        rcases hm with rfl | hm
        · exact le_rfl
        · exact (List.pairwise_cons.mp hP).1 m hm
      have hs : M.sum = m + M''.sum := by rw [hperm.sum_eq]; simp
      have hl : M.length = M''.length + 1 := by rw [hperm.length_eq]; simp
      have := ih (cum + c) M'' (List.pairwise_cons.mp hP).2 hsub h (by linarith)
      omega

private lemma kMin_le (p : Params) (S : Finset (Fin p.nJ)) (hD : (∑ i, p.d i) ≤ ∑ j ∈ S, p.u j)
    (hpos : 0 < ∑ i, p.d i) : kMin p ≤ S.card := by
  unfold kMin
  have hsorted : ((List.ofFn p.u).mergeSort (fun a b => decide (b ≤ a))).Pairwise (· ≥ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : ℝ => decide (b ≤ a))
      (by intro a b c h1 h2; simp at *; linarith)
      (by intro a b; simp; exact le_total _ _) (List.ofFn p.u)
    simpa using this
  have hperm := List.mergeSort_perm (List.ofFn p.u) (fun a b : ℝ => decide (b ≤ a))
  have hsub : (S.toList.map p.u).Subperm ((List.ofFn p.u).mergeSort (fun a b => decide (b ≤ a))) := by
    refine List.Subperm.trans ?_ hperm.symm.subperm
    rw [List.ofFn_eq_map]
    have h0 : S.toList.Subperm (List.finRange p.nJ) :=
      List.Nodup.subperm S.nodup_toList (by intro j _; simp)
    obtain ⟨l, hl, hs⟩ := h0
    exact ⟨l.map p.u, hl.map p.u, hs.map p.u⟩
  have := go_le (∑ i, p.d i) _ 0 _ hsorted hsub hpos (by
    have h1 : (S.toList.map p.u).sum = ∑ j ∈ S, p.u j := by
      rw [← Finset.sum_map_toList S p.u]
    rw [h1]; linarith)
  simpa using this

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hF : Feasible p v := h
  have hcast : ∀ i : Fin p.nI, ∑ j : Fin p.nJ, (v.x i j : ℝ) = 1 := by
    intro i
    have h2 : ((∑ j : Fin p.nJ, v.x i j : ℤ) : ℝ) = 1 := by exact_mod_cast hF.hassign i
    push_cast at h2
    exact h2
  have htotal : (∑ i : Fin p.nI, p.d i)
      = ∑ j : Fin p.nJ, ∑ i : Fin p.nI, p.d i * (v.x i j : ℝ) := by
    calc ∑ i : Fin p.nI, p.d i
        = ∑ i : Fin p.nI, ∑ j : Fin p.nJ, p.d i * (v.x i j : ℝ) :=
          Finset.sum_congr rfl (fun i _ => by rw [← Finset.mul_sum, hcast i, mul_one])
      _ = _ := Finset.sum_comm
  have hpos : 0 < ∑ i : Fin p.nI, p.d i :=
    Finset.sum_pos (fun i _ => p.hd_pos i) ⟨⟨0, p.hnI⟩, Finset.mem_univ _⟩
  have hy01 : ∀ j, (v.y j : ℝ) = 0 ∨ (v.y j : ℝ) = 1 := by
    intro j
    rcases hF.hy_bin j with h0 | h0 <;> simp [h0]
  refine ⟨?_, hF.hassign, hF.hcap, ?_⟩
  · set S := Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1) with hS
    have hsumu : ∑ j ∈ S, p.u j = ∑ j, p.u j * (v.y j : ℝ) := by
      rw [hS, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      rcases hF.hy_bin j with h0 | h0 <;> simp [h0]
    have hsumy : (S.card : ℝ) = ∑ j, (v.y j : ℝ) := by
      rw [hS, Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      rcases hF.hy_bin j with h0 | h0 <;> simp [h0]
    have hD : (∑ i, p.d i) ≤ ∑ j ∈ S, p.u j := by
      rw [hsumu, htotal]
      exact Finset.sum_le_sum (fun j _ => hF.hcap j)
    have := kMin_le p S hD hpos
    rw [← hsumy]
    exact_mod_cast this
  · rw [← htotal]
    rcases Nat.eq_zero_or_pos p.nJ with h0 | h0
    · have : (∑ j : Fin p.nJ, (v.y j : ℝ)) = 0 :=
        Finset.sum_eq_zero (fun j _ => absurd j.2 (by omega))
      rw [this]; simp; exact hpos.le
    · have hle : (∑ j : Fin p.nJ, (v.y j : ℝ)) ≤ (p.nJ : ℝ) := by
        calc (∑ j : Fin p.nJ, (v.y j : ℝ)) ≤ ∑ j : Fin p.nJ, (1 : ℝ) :=
              Finset.sum_le_sum (fun j _ => by rcases hy01 j with h | h <;> rw [h] <;> norm_num)
          _ = p.nJ := by simp
      have hn : (0 : ℝ) < p.nJ := by exact_mod_cast h0
      rw [ge_iff_le, div_le_iff₀ hn]
      nlinarith

end EvoCut.Cwlp.CutProof
