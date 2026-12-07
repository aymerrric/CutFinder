/- LIBRARY LABELS
name:       tsp_qwen2.5-coder-14b_allemagne_20261111_115649_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen2.5-coder-14b_allemagne_20261111_115649_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Both parents implement the same 2-cycle elimination cut, which enforces that for every pair of cities, at most one of the two arcs between them is used. This cut is valid and effective for the TSP, as it removes fractional LP points that use both directions at 0.5, thereby tightening the LP relaxation. Since both parents have the same fitness, we can consider combining this cut with another type o...
families:   2-cycle elimination; subtour on 3 nodes
labels:     2-cycle elimination; subtour elimination on node sets (size-3 non-depot triples); generalized subtour elimination (GSEC) for |S|=3; comb-style cuts on triples of non-depot cities
techniques: a tour leaves each city exactly once, so each row sum over S is between 0 and 1; sum of binaries equal to 1 has one nonzero term (other entries are zero); MTZ positions strictly increase along each used arc between non-depot cities; a closed set of non-depot nodes where every node has an outgoing arc inside it is impossible (take the node with maximum MTZ position); 2-cycle between non-depot nodes gives contradictory MTZ inequalities u_i < u_j and u_j < u_i; 2-cycle through the depot forces the remaining non-depot nodes into a closed set, since in/out degree of the depot and j are used up; some node of S has no outgoing arc inside S, so the sum of row sums is strictly less than |S|; strict sum comparison over a finset with integer cast to conclude sum ≤ |S| - 1
summary:    The cut states that x_ij + x_ji ≤ 1 for all i<j, and that the total of arcs inside any 3-element set of non-depot cities is at most 2. The proof shows via an MTZ maximum-position argument that no non-depot set can be closed under chosen outgoing arcs; 2-cycles are refuted by MTZ (non-depot case) or by degree constraints leaving a closed remainder (depot case), and for triples some node has zero inside-out-degree while every row sum is at most 1, giving a strict inequality.
lines:      144 (proof part 131)
prover:     sonnet agent   source: tsp_qwen2.5-coder-14b_allemagne_20261111_115649_sonnet_agent   added: 2026-12-05
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma one_unique {m : ℕ} (f : Fin m → ℤ) (hb : ∀ i, f i = 0 ∨ f i = 1)
  lemma no_closed (p : Params) (v : Vars p) (hf : Feasible p v) (A : Finset (Fin p.n))
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The 2-cycle cuts for `i < j`, and the size-3 "comb" cuts on triples of non-depot cities (Python cities 2..n, Lean indices ≠ depot). -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ S : Finset (Fin p.n), S.card = 3 → depot p ∉ S →
    ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then v.x i j else 0) ≤ (S.card : ℤ) - 1)

private lemma one_unique {m : ℕ} (f : Fin m → ℤ) (hb : ∀ i, f i = 0 ∨ f i = 1)
    (hs : ∑ j, f j = 1) (a b : Fin m) (ha : f a = 1) (hab : b ≠ a) : f b = 0 := by
  rcases hb b with h | h
  · exact h
  · exfalso
    have h2 : ∑ j ∈ ({a, b} : Finset (Fin m)), f j ≤ ∑ j, f j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => by rcases hb j with h | h <;> omega)
    rw [Finset.sum_pair hab.symm] at h2
    omega

private lemma no_closed (p : Params) (v : Vars p) (hf : Feasible p v) (A : Finset (Fin p.n))
    (hne : A.Nonempty) (hA : depot p ∉ A) (h : ∀ i ∈ A, ∃ j ∈ A, v.x i j = 1) : False := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image A v.u hne
  obtain ⟨m, hm, hxm⟩ := h k hk
  have hkd : k ≠ depot p := fun e => hA (e ▸ hk)
  have hmd : m ≠ depot p := fun e => hA (e ▸ hm)
  have hkm : k ≠ m := fun e => by have := hf.hx_self k; subst e; omega
  have h1 := hf.hmtz k m hkd hmd hkm
  have h2 := hmax m hm
  rw [hxm] at h1
  omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf
  have hf : Feasible p v := hf
  refine ⟨?_, ?_⟩
  · intro i j hij
    by_contra hcon
    have hb1 := hf.hx_bin i j
    have hb2 := hf.hx_bin j i
    have h1 : v.x i j = 1 := by omega
    have h2 : v.x j i = 1 := by omega
    have hjd : j ≠ depot p := by
      intro e
      have : (depot p) ≤ i := Nat.zero_le _
      rw [e] at hij
      exact absurd hij (not_lt.mpr this)
    by_cases hid : i = depot p
    · subst hid
      have hn := p.hn
      obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin p.n, k ≠ depot p ∧ k ≠ j := by
        by_contra hno
        push_neg at hno
        have hsub : (Finset.univ : Finset (Fin p.n)) ⊆ {depot p, j} := by
          intro k _
          by_cases hk : k = depot p
          · simp [hk]
          · simp [hno k hk]
        have h3 := Finset.card_le_card hsub
        have h4 : ({depot p, j} : Finset (Fin p.n)).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ, Fintype.card_fin] at h3
        omega
      refine no_closed p v hf (Finset.univ.filter (fun k => k ≠ depot p ∧ k ≠ j))
        ⟨k, by simp [hk1, hk2]⟩ (by simp) ?_
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hout := hf.hout a
      have hex : ∃ m, v.x a m = 1 := by
        by_contra hno
        push_neg at hno
        have : ∑ m, v.x a m = 0 := Finset.sum_eq_zero (fun m _ => by
          rcases hf.hx_bin a m with h | h
          · exact h
          · exact absurd h (hno m))
        omega
      obtain ⟨m, hm⟩ := hex
      refine ⟨m, ?_, hm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro e
        subst e
        have := one_unique (fun i => v.x i (depot p)) (fun i => hf.hx_bin i _) (hf.hin _) j a
          h2 ha.2
        simp only at this
        omega
      · intro e
        subst e
        have := one_unique (fun i => v.x i m) (fun i => hf.hx_bin i _) (hf.hin _) (depot p) a
          h1 ha.1
        simp only at this
        omega
    · have h3 := hf.hmtz i j hid hjd (ne_of_lt hij)
      have h4 := hf.hmtz j i hjd hid (ne_of_lt hij).symm
      rw [h1] at h3
      rw [h2] at h4
      omega
  · intro S hS hd
    have hrow : ∀ i ∈ S, 0 ≤ ∑ j ∈ S, (if i ≠ j then v.x i j else 0) ∧
        ∑ j ∈ S, (if i ≠ j then v.x i j else 0) ≤ 1 := by
      intro i _
      constructor
      · exact Finset.sum_nonneg (fun j _ => by
          split_ifs
          · rcases hf.hx_bin i j with h | h <;> omega
          · exact le_refl _)
      · calc ∑ j ∈ S, (if i ≠ j then v.x i j else 0) ≤ ∑ j, v.x i j := by
              calc _ ≤ ∑ j ∈ S, v.x i j := Finset.sum_le_sum (fun j _ => by
                      split_ifs
                      · exact le_refl _
                      · rcases hf.hx_bin i j with h | h <;> omega)
                _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      (fun j _ _ => by rcases hf.hx_bin i j with h | h <;> omega)
          _ = 1 := hf.hout i
    have hS0 : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    have hzero : ∃ i ∈ S, ∑ j ∈ S, (if i ≠ j then v.x i j else 0) = 0 := by
      by_contra hno
      push_neg at hno
      refine no_closed p v hf S hS0 hd ?_
      intro i hi
      have hne := hno i hi
      by_contra hc
      push_neg at hc
      apply hne
      refine Finset.sum_eq_zero (fun j hj => ?_)
      split_ifs with hij
      · rcases hf.hx_bin i j with h | h
        · exact h
        · exact absurd h (hc j hj)
      · rfl
    obtain ⟨i0, hi0, hz⟩ := hzero
    have hlt : ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then v.x i j else 0) < ∑ i ∈ S, (1 : ℤ) :=
      Finset.sum_lt_sum (fun i hi => (hrow i hi).2) ⟨i0, hi0, by rw [hz]; omega⟩
    rw [Finset.sum_const, hS] at hlt
    rw [hS]
    rw [nsmul_eq_mul, mul_one] at hlt
    push_cast at hlt ⊢
    omega

end EvoCut.Tsp.CutProof
