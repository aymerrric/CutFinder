/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_dindon_20261110_075438_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_dindon_20261110_075438_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Since both parents apply the same 2-cycle elimination constraint, I will enhance this cut by incorporating a logical relationship that also considers the MTZ variables. This hybrid approach strengthens the formulation by combining arc-based restrictions with position-based constraints to better eliminate fractional solutions while maintaining validity across all instance sizes.
families:   2-cycle elimination; lifted MTZ; depot position bounds
labels:     2-cycle elimination (subtour elimination of length 2); enhanced (lifted) MTZ inequality for ordered city pairs; MTZ position bounds linking x_ij to u_i - u_j; arc-pair packing x_ij + x_ji <= 1
techniques: binary arc variables: x_ij + x_ji > 1 forces both equal to 1; adding the two MTZ constraints for arcs i->j and j->i with both x = 1 gives a contradiction; pair of distinct nonnegative terms is bounded by the sum, so in-degree 1 at a node forbids two incoming arcs; depot is the minimal index, so i < j implies j is not the depot; 2-cycle through the depot: pick the non-depot city with maximal MTZ position, whose successor must have larger position, contradicting maximality; existence of a third city (n >= 3) outside {depot, j} via a cardinality argument; out-degree 1 gives a successor arc for each city; case split on binary x_ij: if 0, use the MTZ position bounds u_i <= hi and u_j >= lo; if 1, reuse the original MTZ constraint
summary:    The cut states that no two opposite arcs can both be used (2-cycle elimination for i<j) and that for non-depot i<j the MTZ inequality is lifted with coefficient n-1 on x_ij. The proof handles 2-cycles by adding the two MTZ constraints for non-depot pairs and, for 2-cycles through the depot, using a maximal-position third city whose successor contradicts maximality, while the lifted MTZ bound follows from a binary case split on x_ij using the position bounds.
lines:      113 (proof part 100)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_dindon_20261110_075438_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma pair_le {n : ℕ} (f : Fin n → ℤ) (h : ∀ i, 0 ≤ f i) (a b : Fin n) (hab : a ≠ b)
  lemma x_nonneg (p : Params) (v : Vars p) (hf : Feasible p v) (i j : Fin p.n)
  lemma depot_le (p : Params) (i : Fin p.n) : depot p ≤ i
  lemma key (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.n)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The cut: 2-cycle elimination for i < j, plus an enhanced MTZ inequality for i < j with both cities different from the depot. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i < j →
    v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j ≤ (p.n : ℤ) - 2)

private lemma pair_le {n : ℕ} (f : Fin n → ℤ) (h : ∀ i, 0 ≤ f i) (a b : Fin n) (hab : a ≠ b) :
    f a + f b ≤ ∑ i, f i := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := f) (Finset.subset_univ {a, b})
    (fun i _ _ => h i)
  rwa [Finset.sum_pair hab] at this

private lemma x_nonneg (p : Params) (v : Vars p) (hf : Feasible p v) (i j : Fin p.n) :
    0 ≤ v.x i j := by
  rcases hf.hx_bin i j with h | h <;> omega

private lemma depot_le (p : Params) (i : Fin p.n) : depot p ≤ i := by
  show (0 : ℕ) ≤ i.val
  omega

private lemma key (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.n)
    (hj : j ≠ depot p) (h1 : v.x (depot p) j = 1) (h2 : v.x j (depot p) = 1) : False := by
  have hex : ∃ k, k ≠ depot p ∧ k ≠ j := by
    by_contra h
    push_neg at h
    have hsub : (Finset.univ : Finset (Fin p.n)) ⊆ {depot p, j} := fun k _ => by
      by_cases hk : k = depot p
      · simp [hk]
      · simp [h k hk]
    have h3 := Finset.card_le_card hsub
    have h4 := Finset.card_le_two (a := depot p) (b := j)
    simp at h3
    have := p.hn
    omega
  obtain ⟨k0, hk0, hk0'⟩ := hex
  have hne : (Finset.univ.filter (fun k : Fin p.n => k ≠ depot p ∧ k ≠ j)).Nonempty :=
    ⟨k0, by simp [hk0, hk0']⟩
  obtain ⟨k, hkS, hmax⟩ := Finset.exists_max_image _ (fun k => v.u k) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkS hmax
  obtain ⟨hk1, hk2⟩ := hkS
  have hex2 : ∃ l, v.x k l = 1 := by
    by_contra h
    push_neg at h
    have h0 : ∀ l, v.x k l = 0 := fun l => by
      rcases hf.hx_bin k l with h' | h'
      · exact h'
      · exact absurd h' (h l)
    have := hf.hout k
    simp [h0] at this
  obtain ⟨l, hl⟩ := hex2
  have hld : v.x k (depot p) = 0 := by
    have := pair_le (fun i => v.x i (depot p)) (fun i => x_nonneg p v hf i _) k j hk2
    have h5 := hf.hin (depot p)
    have := x_nonneg p v hf k (depot p)
    simp only at *
    omega
  have hlj : v.x k j = 0 := by
    have := pair_le (fun i => v.x i j) (fun i => x_nonneg p v hf i _) k (depot p) hk1
    have h5 := hf.hin j
    have := x_nonneg p v hf k j
    simp only at *
    omega
  have hl1 : l ≠ depot p := by
    rintro rfl; omega
  have hl2 : l ≠ j := by
    rintro rfl; omega
  have hl3 : l ≠ k := by
    rintro rfl; have := hf.hx_self l; omega
  have := hmax l ⟨hl1, hl2⟩
  have := hf.hmtz k l hk1 hl1 (Ne.symm hl3)
  rw [hl] at this
  omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf
  refine ⟨?_, ?_⟩
  · intro i j hij
    by_contra hlt
    push_neg at hlt
    have hb1 := hf.hx_bin i j
    have hb2 := hf.hx_bin j i
    have e1 : v.x i j = 1 := by omega
    have e2 : v.x j i = 1 := by omega
    have hjd : j ≠ depot p := by
      intro h
      have := depot_le p i
      rw [h] at hij
      exact absurd hij (not_lt.mpr this)
    by_cases hi : i = depot p
    · subst hi
      exact key p v hf j hjd e1 e2
    · have m1 := hf.hmtz i j hi hjd (ne_of_lt hij)
      have m2 := hf.hmtz j i hjd hi (ne_of_gt hij)
      rw [e1] at m1
      rw [e2] at m2
      omega
  · intro i j hi hj hij
    have hne : i ≠ j := ne_of_lt hij
    have m := hf.hmtz i j hi hj hne
    have hi2 := hf.hu_hi i hi
    have hj2 := hf.hu_lo j hj
    rcases hf.hx_bin i j with h | h
    · rw [h]; omega
    · rw [h] at m ⊢; omega

end EvoCut.Tsp.CutProof
