/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_epervier_20261116_215943_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_epervier_20261116_215943_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This hybrid cut combines the global connectivity enforcement of Parent 1 with the lifted MTZ strengthening of Parent 2. It creates a novel constraint that prevents fractional cycles while simultaneously tightening the MTZ formulation. The approach uses a subset-based connectivity constraint (like Parent 1) but enhances it with lifted coefficients (like Parent 2) to create a more effective cut that...
families:   depot position bounds; 2-cycle elimination
labels:     lifted MTZ bounds (Desrochers-Laporte); 2-subset out-flow cut (subtour elimination on node pairs); 2-cycle elimination
techniques: binary x with sum of incoming arcs equal to 1 implies other incoming arcs into the same node are 0; lifted MTZ follows from MTZ constraint plus bounds u_i <= n-1 and u_j >= 2 on non-depot nodes; case split on x_ij in {0,1} for lifted MTZ; a 2-cycle a->b->a between non-depot nodes gives contradictory MTZ inequalities u_a - u_b + 1 <= 0 and u_b - u_a + 1 <= 0; if no arc leaves {a,b} to other nodes then x_ab = x_ba = 1 since out-flow of each is 1; when the pair contains the depot, pick the node outside the pair with maximal u, which has an outgoing arc to a node outside the pair; that arc leads to a non-depot node with u_j <= u_m, contradicting the MTZ increase u_j >= u_m + 1; the pair {a,b} must be a proper subset of nodes since n is greater than 2, so the outside set is nonempty
summary:    The cut states the lifted MTZ inequality u_i - u_j + (n-1) x_ij <= n-2 for non-depot pairs, and that at least one arc leaves every pair {a,b} to a node outside it. The lifted MTZ part follows from case analysis on the binary x_ij using the u bounds, and the pair out-flow part is proved by contradiction: no exit arc forces a 2-cycle, which is ruled out either by contradictory MTZ inequalities (non-depot pair) or, if the depot is in the pair, by an outside node with maximal u whose successor violates MTZ ordering.
lines:      125 (proof part 110)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_epervier_20261116_215943_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma in_zero {p : Params} {v : Vars p} (hf : Feasible p v) (j b c : Fin p.n)
  lemma part2 {p : Params} {v : Vars p} (hf : Feasible p v) (a b : Fin p.n) (hab : a < b)
  lemma part1 {p : Params} {v : Vars p} (hf : Feasible p v) (i j : Fin p.n)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The cut: lifted MTZ inequalities for non-depot pairs, plus a 2-subset out-flow constraint for every pair of cities. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i ≠ j →
    v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j ≤ (p.n : ℤ) - 2) ∧
  (∀ a b : Fin p.n, a < b →
    1 ≤ ∑ i ∈ ({a, b} : Finset (Fin p.n)),
      ∑ j ∈ (Finset.univ.filter (fun j : Fin p.n => j ≠ a ∧ j ≠ b)), v.x i j)

private lemma in_zero {p : Params} {v : Vars p} (hf : Feasible p v) (j b c : Fin p.n)
    (hbc : b ≠ c) (h : v.x b j = 1) : v.x c j = 0 := by
  have hle : ∑ i ∈ ({b, c} : Finset (Fin p.n)), v.x i j ≤ ∑ i : Fin p.n, v.x i j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => by rcases hf.hx_bin i j with h | h <;> omega)
  rw [Finset.sum_pair hbc, hf.hin j, h] at hle
  rcases hf.hx_bin c j with h' | h' <;> omega

private lemma part2 {p : Params} {v : Vars p} (hf : Feasible p v) (a b : Fin p.n) (hab : a < b) :
    1 ≤ ∑ i ∈ ({a, b} : Finset (Fin p.n)),
      ∑ j ∈ (Finset.univ.filter (fun j : Fin p.n => j ≠ a ∧ j ≠ b)), v.x i j := by
  have hne : a ≠ b := ne_of_lt hab
  by_contra hlt
  have hnn : ∀ i j, 0 ≤ v.x i j := fun i j => by rcases hf.hx_bin i j with h | h <;> omega
  have h0 : ∑ i ∈ ({a, b} : Finset (Fin p.n)),
      ∑ j ∈ (Finset.univ.filter (fun j : Fin p.n => j ≠ a ∧ j ≠ b)), v.x i j = 0 := by
    have : 0 ≤ ∑ i ∈ ({a, b} : Finset (Fin p.n)),
      ∑ j ∈ (Finset.univ.filter (fun j : Fin p.n => j ≠ a ∧ j ≠ b)), v.x i j :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j))
    omega
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j))).1 h0
  have hcross : ∀ i, (i = a ∨ i = b) → ∀ j, j ≠ a → j ≠ b → v.x i j = 0 := by
    intro i hi j hja hjb
    have hi' : i ∈ ({a, b} : Finset (Fin p.n)) := by simpa using hi
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).1 (h1 i hi')
    exact h2 j (by simp [hja, hjb])
  have hab1 : v.x a b = 1 := by
    have := hf.hout a
    rw [Finset.sum_eq_single b] at this
    · exact this
    · intro j _ hj
      by_cases hja : j = a
      · subst hja; exact hf.hx_self j
      · exact hcross a (Or.inl rfl) j hja hj
    · simp
  have hba1 : v.x b a = 1 := by
    have := hf.hout b
    rw [Finset.sum_eq_single a] at this
    · exact this
    · intro j _ hj
      by_cases hjb : j = b
      · subst hjb; exact hf.hx_self j
      · exact hcross b (Or.inr rfl) j hj hjb
    · simp
  by_cases hd : a ≠ depot p ∧ b ≠ depot p
  · have m1 := hf.hmtz a b hd.1 hd.2 hne
    have m2 := hf.hmtz b a hd.2 hd.1 hne.symm
    rw [hab1] at m1
    rw [hba1] at m2
    linarith
  · have hdep : a = depot p ∨ b = depot p := by tauto
    have hRne : (Finset.univ.filter (fun j : Fin p.n => j ≠ a ∧ j ≠ b)).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hem
      have hsub : (Finset.univ : Finset (Fin p.n)) ⊆ {a, b} := by
        intro i _
        have := hem (Finset.mem_univ i)
        simp only [not_and_or, not_not] at this
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      have h3 := Finset.card_le_card hsub
      have h2 := Finset.card_le_two (a := a) (b := b)
      rw [Finset.card_univ, Fintype.card_fin] at h3
      have := p.hn
      omega
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ v.u hRne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm hmax
    have hmd : m ≠ depot p := by
      rcases hdep with h | h
      · rw [← h]; exact hm.1
      · rw [← h]; exact hm.2
    have hex : ∃ j, v.x m j ≠ 0 := by
      by_contra hno
      push_neg at hno
      have := hf.hout m
      simp [hno] at this
    obtain ⟨j, hj⟩ := hex
    have hma : v.x m a = 0 := in_zero hf a b m hm.2.symm hba1
    have hmb : v.x m b = 0 := in_zero hf b a m hm.1.symm hab1
    have hja : j ≠ a := fun h => hj (h ▸ hma)
    have hjb : j ≠ b := fun h => hj (h ▸ hmb)
    have hjm : j ≠ m := fun h => hj (h ▸ hf.hx_self m)
    have hjd : j ≠ depot p := by
      rcases hdep with h | h
      · rw [← h]; exact hja
      · rw [← h]; exact hjb
    have hx1 : v.x m j = 1 := by
      rcases hf.hx_bin m j with h | h
      · exact absurd h hj
      · exact h
    have m1 := hf.hmtz m j hmd hjd hjm.symm
    rw [hx1] at m1
    have := hmax j ⟨hja, hjb⟩
    linarith

private lemma part1 {p : Params} {v : Vars p} (hf : Feasible p v) (i j : Fin p.n)
    (hi : i ≠ depot p) (hj : j ≠ depot p) (hij : i ≠ j) :
    v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j ≤ (p.n : ℤ) - 2 := by
  have h1 := hf.hu_hi i hi
  have h2 := hf.hu_lo j hj
  have h3 := hf.hmtz i j hi hj hij
  rcases hf.hx_bin i j with h | h
  · rw [h]; linarith
  · rw [h] at h3 ⊢; linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf
  have hf' : Feasible p v := hf
  exact ⟨fun i j hi hj hij => part1 hf' i j hi hj hij, fun a b hab => part2 hf' a b hab⟩
