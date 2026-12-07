/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_murene_20261110_233915_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_murene_20261110_233915_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       I will create a hybrid cut that combines the most effective elements from both parents while avoiding their weaknesses. The cut will retain the 2-cycle elimination constraints from Parent 1 to prevent fractional subtours, incorporate the degree limiting constraints from Parent 2 to control connection counts, and strengthen the MTZ constraints with a lifting technique. This approach ensures all val...
families:   2-cycle elimination; degree rows
labels:     2-cycle elimination; degree bound on node (in-degree plus out-degree at most 2); MTZ constraints on non-depot node pairs; strong linking x_ij <= sum_k x_kj (connectivity via in-degree)
techniques: binary arc variables with in-degree exactly 1 force at most one incoming arc per node; sum of in-degree and out-degree each equal to 1 gives total at most 2; adding the two MTZ constraints for i,j and j,i with both arcs set to 1 gives a contradiction (n*2 <= 2n-2 violated); nonlinear arithmetic on the two MTZ inequalities to rule out a 2-cycle between non-depot nodes; depot 2-cycle excluded by picking a non-depot node k with maximal u among remaining nodes and following its outgoing arc; the successor of the max-u node cannot be the depot or j by in-degree uniqueness, so it lies in the set and contradicts maximality via MTZ; column uniqueness: if x_ac = 1 then x_bc = 0 for b != a, from in-degree sum equal to 1 and nonnegativity; x_ij is bounded by 1 and in-degree sum equals 1, so x_ij <= sum_k x_kj
summary:    The cut combines 2-cycle elimination x_ij + x_ji <= 1, a degree bound of at most 2 per node, the MTZ constraint repeated for all non-depot ordered pairs, and the linking bound x_ij <= sum_k x_kj. The proof derives the degree, MTZ and linking parts directly from the in-degree/out-degree equalities and binarity, and for 2-cycles uses MTZ pair addition between non-depot nodes and, for a depot 2-cycle, a max-u extremal argument showing the successor of the highest-position remaining node would contradict maximality.
lines:      88 (proof part 73)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_murene_20261110_233915_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma no_two_cycle (p : Params) (v : Vars p) (h : Feasible p v) (j : Fin p.n)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The hybrid cut: 2-cycle elimination, degree bound, repeated MTZ constraints, and connectivity constraints. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ i : Fin p.n, (∑ j : Fin p.n, v.x i j) + (∑ j : Fin p.n, v.x j i) ≤ 2) ∧
  (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i ≠ j →
    v.u i - v.u j + (p.n : ℤ) * v.x i j ≤ (p.n : ℤ) - 1) ∧
  (∀ i j : Fin p.n, i ≠ j → v.x i j ≤ ∑ k : Fin p.n, v.x k j)

private lemma no_two_cycle (p : Params) (v : Vars p) (h : Feasible p v) (j : Fin p.n)
    (hj : j ≠ depot p) (h1 : v.x (depot p) j = 1) (h2 : v.x j (depot p) = 1) : False := by
  have nn : ∀ a b, 0 ≤ v.x a b := fun a b => by rcases h.hx_bin a b with h | h <;> omega
  have col : ∀ a b c : Fin p.n, a ≠ b → v.x a c = 1 → v.x b c = 0 := by
    intro a b c hab ha
    have h3 : v.x a c + v.x b c ≤ ∑ k, v.x k c := by
      rw [← Finset.sum_pair (f := fun k => v.x k c) hab]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => nn _ _)
    have := h.hin c
    have := nn b c
    omega
  set S : Finset (Fin p.n) := (Finset.univ.erase (depot p)).erase j with hS
  have hcard : S.card = p.n - 1 - 1 := by
    rw [hS, Finset.card_erase_of_mem (by simp [hj]), Finset.card_erase_of_mem (by simp)]
    simp
  have hne : S.Nonempty := by
    rw [← Finset.card_pos, hcard]; have := p.hn; omega
  obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S v.u hne
  have hk1 : k ≠ j := (Finset.mem_erase.mp hkS).1
  have hk2 : k ≠ depot p := (Finset.mem_erase.mp (Finset.mem_erase.mp hkS).2).1
  obtain ⟨l, hl⟩ : ∃ l, v.x k l = 1 := by
    by_contra hcon
    push_neg at hcon
    have : ∑ l, v.x k l = 0 := Finset.sum_eq_zero (fun l _ => by
      rcases h.hx_bin k l with h | h
      · exact h
      · exact absurd h (hcon l))
    have := h.hout k
    omega
  have hlk : l ≠ k := fun e => by have := h.hx_self k; subst e; omega
  have hld : l ≠ depot p := fun e => by
    subst e
    have := col j k (depot p) (Ne.symm hk1) h2
    omega
  have hlj : l ≠ j := fun e => by
    subst e
    have := col (depot p) k l (Ne.symm hk2) h1
    omega
  have hlS : l ∈ S := by simp [hS, hld, hlj]
  have := hkmax l hlS
  have := h.hmtz k l hk2 hld (Ne.symm hlk)
  rw [hl] at this
  omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hn : (4 : ℤ) ≤ p.n := by exact_mod_cast p.hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i = depot p
    · subst hi
      have hj : j ≠ depot p := Ne.symm (ne_of_lt hij)
      by_contra hc
      rcases h.hx_bin (depot p) j with h1 | h1 <;> rcases h.hx_bin j (depot p) with h2 | h2 <;>
        try omega
      exact no_two_cycle p v h j hj h1 h2
    · by_cases hj : j = depot p
      · subst hj
        exfalso
        have : (depot p).val = 0 := rfl
        have := Fin.lt_def.mp hij
        omega
      · have a1 := h.hmtz i j hi hj (ne_of_lt hij)
        have a2 := h.hmtz j i hj hi (ne_of_gt hij)
        by_contra hc
        nlinarith
  · intro i
    rw [h.hout i, h.hin i]; norm_num
  · exact fun i j hi hj hij => h.hmtz i j hi hj hij
  · intro i j _
    have := h.hin j
    have : v.x i j ≤ 1 := by rcases h.hx_bin i j with h | h <;> omega
    linarith
