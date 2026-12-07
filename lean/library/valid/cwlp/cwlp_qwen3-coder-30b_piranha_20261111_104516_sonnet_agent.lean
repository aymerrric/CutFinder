/- LIBRARY LABELS
name:       cwlp_qwen3-coder-30b_piranha_20261111_104516_sonnet_agent
claim:      valid
problem:    cwlp
python:     cwlp_qwen3-coder-30b_piranha_20261111_104516_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This complementary cut combines the robust minimum opening constraint from Parent 2 with the auxiliary variable linking approach from Parent 1, but introduces a novel demand-based clustering mechanism that groups warehouses by their capacity utilization ratios while ensuring that clusters of warehouses with similar efficiency patterns are either all opened or all closed. Unlike Parent 1's overly c...
families:   minimum number of warehouses; strong linking; model rows repeated
labels:     minimum number of open facilities cover (sum y >= k_min); facility cover by capacity; linking z <= y with binary z; trivial cluster constraints y_a + y_b <= 1 + y_a + y_b
techniques: total demand equals sum over facilities of assigned demand because each customer is assigned exactly once; assigned demand at each facility is at most capacity times y (capacity constraint); open facilities S = {j : y_j = 1} have total capacity at least total demand; sum of binaries y equals cardinality of the support set S; the sum of any k capacities is at most the sum of the k largest capacities (sorted prefix bound); exchange argument on sublists: removing the head of a sub-multiset keeps it a sub-multiset of the tail, by induction on the sorted list; k_min is the infimum of a set of naturals, so any member k bounds it (Nat.sInf_le); z = 0 satisfies binary and z <= y because y is binary
summary:    The cut states that the number of open facilities is at least k_min, the least number of largest capacities covering total demand, together with a trivial z <= y linking and tautological pair constraints. The proof shows the open set S has capacity at least total demand, bounds the sum of its capacities by the sum of the |S| largest sorted capacities via an induction with an exchange lemma, and concludes k_min <= |S| = sum y; z is taken as 0.
lines:      134 (proof part 110)
prover:     sonnet agent   source: cwlp_qwen3-coder-30b_piranha_20261111_104516_sonnet_agent   added: 2026-12-01
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma exch (a : ℝ) (rest M : List ℝ) (hM : M.Subperm (a :: rest)) (hne : M ≠ [])
  lemma take_ge : ∀ (L : List ℝ), L.Pairwise (· ≥ ·) → ∀ M : List ℝ, M.Subperm L →
  lemma kMin_le (p : Params) (S : Finset (Fin p.nJ)) (hD : (∑ i, p.d i) ≤ ∑ j ∈ S, p.u j)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Cwlp

open BigOperators Finset

namespace EvoCut.Cwlp.CutProof

/-- Capacities sorted in decreasing order, as `sorted(u.values(), reverse=True)` in the Python code. -/
noncomputable def sortedCaps (p : Params) : List ℝ :=
  open Classical in
  (List.ofFn p.u).mergeSort (fun a b => decide (b ≤ a))

/-- `k_min`: the smallest `k ≥ 1` (up to `nJ`) whose `k` largest capacities cover the total demand. -/
noncomputable def kMin (p : Params) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ k ≤ p.nJ ∧ (∑ i : Fin p.nI, p.d i) ≤ ((sortedCaps p).take k).sum}

/-- The cut: `sum y ≥ k_min`, binary `z` with `z ≤ y`, and the cluster constraints, which read `y_a + y_b ≤ 1 + y_a + y_b` and so hold for every pair. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ((kMin p : ℕ) : ℤ) ≤ ∑ j : Fin p.nJ, v.y j ∧
  (∃ z : Fin p.nJ → ℤ,
    (∀ j, z j = 0 ∨ z j = 1) ∧
    (∀ j, z j ≤ v.y j)) ∧
  (∀ a b : Fin p.nJ, a < b → v.y a + v.y b ≤ 1 + v.y a + v.y b)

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

private lemma take_ge : ∀ (L : List ℝ), L.Pairwise (· ≥ ·) → ∀ M : List ℝ, M.Subperm L →
    M.sum ≤ (L.take M.length).sum := by
  intro L
  induction L with
  | nil =>
    intro _ M hM
    have : M = [] := List.subperm_nil.mp hM
    subst this; simp
  | cons c t ih =>
    intro hP M hM
    by_cases hne : M = []
    · subst hne; simp
    · obtain ⟨m, M'', hperm, hsub, hm⟩ := exch c t M hM hne
      have hmc : m ≤ c := by
        rcases hm with rfl | hm
        · exact le_rfl
        · exact (List.pairwise_cons.mp hP).1 m hm
      have hs : M.sum = m + M''.sum := by rw [hperm.sum_eq]; simp
      have hl : M.length = M''.length + 1 := by rw [hperm.length_eq]; simp
      have := ih (List.pairwise_cons.mp hP).2 M'' hsub
      rw [hs, hl, List.take_succ_cons, List.sum_cons]
      linarith

private lemma kMin_le (p : Params) (S : Finset (Fin p.nJ)) (hD : (∑ i, p.d i) ≤ ∑ j ∈ S, p.u j)
    (hpos : 0 < ∑ i, p.d i) : kMin p ≤ S.card := by
  unfold kMin
  apply Nat.sInf_le
  have hsorted : (sortedCaps p).Pairwise (· ≥ ·) := by
    unfold sortedCaps
    have := List.pairwise_mergeSort (le := fun a b : ℝ => decide (b ≤ a))
      (by intro a b c h1 h2; simp at *; linarith)
      (by intro a b; simp; exact le_total _ _) (List.ofFn p.u)
    simpa using this
  have hperm : (List.ofFn p.u).Perm (sortedCaps p) := by
    unfold sortedCaps
    exact (List.mergeSort_perm (List.ofFn p.u) (fun a b : ℝ => decide (b ≤ a))).symm
  have hsub : (S.toList.map p.u).Subperm (sortedCaps p) := by
    refine List.Subperm.trans ?_ hperm.subperm
    rw [List.ofFn_eq_map]
    have h0 : S.toList.Subperm (List.finRange p.nJ) :=
      List.Nodup.subperm S.nodup_toList (by intro j _; simp)
    obtain ⟨l, hl, hs⟩ := h0
    exact ⟨l.map p.u, hl.map p.u, hs.map p.u⟩
  have h1 : (S.toList.map p.u).sum = ∑ j ∈ S, p.u j := by
    rw [← Finset.sum_map_toList S p.u]
  have hlen : (S.toList.map p.u).length = S.card := by simp
  have := take_ge _ hsorted _ hsub
  rw [hlen, h1] at this
  refine ⟨?_, ?_, le_trans hD this⟩
  · rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · rw [Finset.card_eq_zero] at h0
      subst h0
      simp at hD
      linarith
    · exact h0
  · simpa using Finset.card_le_univ S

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
  refine ⟨?_, ⟨fun _ => 0, fun _ => Or.inl rfl, ?_⟩, ?_⟩
  · set S := Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1) with hS
    have hsumu : ∑ j ∈ S, p.u j = ∑ j, p.u j * (v.y j : ℝ) := by
      rw [hS, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      rcases hF.hy_bin j with h0 | h0 <;> simp [h0]
    have hsumy : (S.card : ℤ) = ∑ j, v.y j := by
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
  · intro j
    rcases hF.hy_bin j with h0 | h0 <;> simp [h0]
  · intro a b _
    linarith

end EvoCut.Cwlp.CutProof
