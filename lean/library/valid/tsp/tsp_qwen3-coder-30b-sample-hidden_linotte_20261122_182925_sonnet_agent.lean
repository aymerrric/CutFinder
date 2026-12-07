/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b-sample-hidden_linotte_20261122_182925_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b-sample-hidden_linotte_20261122_182925_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       I need to fix the cut to use the correct variable references. The issue is that I'm trying to access `m._u` and `m._n` directly instead of using the model's variables properly. I'll add a valid cut that strengthens the MTZ constraints by enforcing that for any subset of nodes, the number of edges entering the subset must be at least 1, which helps eliminate fractional solutions earlier in the opti...
families:   2-cycle elimination; lifted MTZ
labels:     subtour elimination on node sets (size-2 sets); 2-cycle elimination; cut-set constraint for S = {a, b}; MTZ-based subtour elimination
techniques: sum of binaries equal to 1 has one nonzero term; sum of nonnegative terms equal to zero forces every term to zero; outflow of each node in S is exactly one arc, so if no arc leaves S it must go inside S (no self-loop); no arc leaving {a,b} forces the 2-cycle x a b = 1 and x b a = 1; MTZ positions strictly increase along an arc, so a 2-cycle between non-depot nodes gives u a < u b and u b < u a, a contradiction; in-degree 1 uniqueness: the unique predecessor of a or b is the other node of the pair; when the depot lies in S, pick the node outside S with maximal MTZ position and follow its successor; the successor of that node lies outside S and has position at least as large, contradicting the strict MTZ increase
summary:    The cut states that for every pair of cities a < b at least one arc leaves {a, b} towards a city outside it, which is the subtour elimination constraint for two-node sets. The proof assumes the sum is zero, so all arcs out of a and b stay inside the pair, which forces a 2-cycle a→b→a; if neither is the depot, MTZ gives a contradiction directly, and if one is the depot, the outside city with maximal MTZ position has a successor that must lie outside the pair (by in-degree uniqueness) with a strictly larger position, contradicting maximality.
lines:      109 (proof part 96)
prover:     sonnet agent   source: tsp_qwen3-coder-30b-sample-hidden_linotte_20261122_182925_sonnet_agent   added: 2026-12-05
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma uniq_one {n : ℕ} (f : Fin n → ℤ) (hb : ∀ j, f j = 0 ∨ f j = 1)
  lemma ex_one {n : ℕ} (f : Fin n → ℤ) (hb : ∀ j, f j = 0 ∨ f j = 1)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- For every pair of cities a < b (S = {a, b}), at least one arc leaves S towards a city outside S. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ a b : Fin p.n, a < b →
    (1 : ℤ) ≤ ∑ i ∈ ({a, b} : Finset (Fin p.n)),
      ∑ j ∈ (Finset.univ \ {a, b} : Finset (Fin p.n)), v.x i j

private lemma uniq_one {n : ℕ} (f : Fin n → ℤ) (hb : ∀ j, f j = 0 ∨ f j = 1)
    (h : ∑ j, f j = 1) : ∀ j k, f j = 1 → f k = 1 → j = k := by
  intro j k hj hk
  by_contra hne
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ ({j, k} : Finset (Fin n)) → 0 ≤ f i := by
    intro i _ _; rcases hb i with h | h <;> omega
  have := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({j, k} : Finset (Fin n))) hnn
  rw [Finset.sum_pair hne] at this
  omega

private lemma ex_one {n : ℕ} (f : Fin n → ℤ) (hb : ∀ j, f j = 0 ∨ f j = 1)
    (h : ∑ j, f j = 1) : ∃ j, f j = 1 := by
  by_contra hne
  push_neg at hne
  have : ∑ j, f j = 0 := Finset.sum_eq_zero (fun j _ => by
    rcases hb j with h | h
    · exact h
    · exact absurd h (hne j))
  omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf a b hab
  show (1 : ℤ) ≤ _
  by_contra hlt
  push_neg at hlt
  have hnn : ∀ i ∈ ({a, b} : Finset (Fin p.n)),
      0 ≤ ∑ j ∈ (Finset.univ \ {a, b} : Finset (Fin p.n)), v.x i j := by
    intro i _
    exact Finset.sum_nonneg (fun j _ => by rcases hf.hx_bin i j with h | h <;> omega)
  have hsum0 : ∑ i ∈ ({a, b} : Finset (Fin p.n)),
      ∑ j ∈ (Finset.univ \ {a, b} : Finset (Fin p.n)), v.x i j = 0 := by
    have := Finset.sum_nonneg hnn
    omega
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum0
  have h0 : ∀ i ∈ ({a, b} : Finset (Fin p.n)), ∀ j, j ≠ a → j ≠ b → v.x i j = 0 := by
    intro i hi j hja hjb
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => by rcases hf.hx_bin i j with h | h <;> omega)).1 (h1 i hi) j
      (by simp [hja, hjb])
  have hne : a ≠ b := hab.ne
  have hab1 : v.x a b = 1 := by
    obtain ⟨j, hj⟩ := ex_one _ (hf.hx_bin a) (hf.hout a)
    by_cases hja : j = a
    · subst hja; rw [hf.hx_self] at hj; omega
    by_cases hjb : j = b
    · subst hjb; exact hj
    · have := h0 a (by simp) j hja hjb; omega
  have hba1 : v.x b a = 1 := by
    obtain ⟨j, hj⟩ := ex_one _ (hf.hx_bin b) (hf.hout b)
    by_cases hjb : j = b
    · subst hjb; rw [hf.hx_self] at hj; omega
    by_cases hja : j = a
    · subst hja; exact hj
    · have := h0 b (by simp) j hja hjb; omega
  by_cases hd : a ≠ depot p ∧ b ≠ depot p
  · have m1 := hf.hmtz a b hd.1 hd.2 hne
    have m2 := hf.hmtz b a hd.2 hd.1 hne.symm
    rw [hab1] at m1
    rw [hba1] at m2
    omega
  · have hdab : a = depot p ∨ b = depot p := by tauto
    have hex : ∃ r, r ≠ a ∧ r ≠ b := by
      by_contra hc
      push_neg at hc
      have hsub : (Finset.univ : Finset (Fin p.n)) ⊆ {a, b} := fun r _ => by
        by_cases hra : r = a
        · simp [hra]
        · simp [hc r hra]
      have := Finset.card_le_card hsub
      have h2 := Finset.card_le_two (a := a) (b := b)
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := p.hn
      omega
    obtain ⟨r0, hr0a, hr0b⟩ := hex
    obtain ⟨r, hrR, hrmax⟩ := Finset.exists_max_image
      (Finset.univ \ {a, b} : Finset (Fin p.n)) v.u ⟨r0, by simp [hr0a, hr0b]⟩
    have hra : r ≠ a := by intro h; subst h; simp at hrR
    have hrb : r ≠ b := by intro h; subst h; simp at hrR
    obtain ⟨j, hj⟩ := ex_one _ (hf.hx_bin r) (hf.hout r)
    have hjr : j ≠ r := by intro h; subst h; rw [hf.hx_self] at hj; omega
    have hin_a := uniq_one (fun i => v.x i a) (fun i => hf.hx_bin i a) (hf.hin a)
    have hin_b := uniq_one (fun i => v.x i b) (fun i => hf.hx_bin i b) (hf.hin b)
    have hja : j ≠ a := by
      intro h; subst h
      exact hrb (hin_a r b hj hba1)
    have hjb : j ≠ b := by
      intro h; subst h
      exact hra (hin_b r a hj hab1)
    have hjR : j ∈ (Finset.univ \ {a, b} : Finset (Fin p.n)) := by simp [hja, hjb]
    have hle := hrmax j hjR
    have hrd : r ≠ depot p := by rcases hdab with h | h <;> rw [← h] <;> assumption
    have hjd : j ≠ depot p := by rcases hdab with h | h <;> rw [← h] <;> assumption
    have m := hf.hmtz r j hrd hjd hjr.symm
    rw [hj] at m
    omega
