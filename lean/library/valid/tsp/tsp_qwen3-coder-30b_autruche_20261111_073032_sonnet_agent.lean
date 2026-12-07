/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_autruche_20261111_073032_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_autruche_20261111_073032_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This hybrid cut combines the pairwise elimination constraints from Parent 2 (which prevent bidirectional edges and ensure validity) with the degree balance constraints from Parent 1 (targeting small subsets). However, it introduces a novel strengthening mechanism by adding flow balance constraints that target individual cities (similar to Parent 1's approach but more focused), which helps eliminat...
families:   2-cycle elimination; subtour on node sets; degree rows
labels:     2-cycle elimination; degree balance on non-depot node sets (subtour-type cut-set inequality, sizes 1 and 2); per-city flow balance (in-degree at least out-degree minus 1); pairwise arc exclusion x_ij + x_ji <= 1
techniques: MTZ constraints on both arcs i->j and j->i with x=1 give contradictory position inequalities; binary variables are nonnegative, so a sum over a subset is bounded by the full sum; out-degree of each city equals 1, so sum over S of out-flows equals |S|; in-degree of each city equals 1, so sum over S of in-flows equals |S|; sum over complement equals total sum minus sum over S; arcs leaving S equal |S| minus internal arcs, likewise for arcs entering S, and the internal sums match by swapping summation order; case split on binary values and omega to derive x_ij + x_ji <= 1 by contradiction; in-degree nonnegative and out-degree equal to 1 give in >= out - 1 after dropping the self-term
summary:    The cut states that no pair of non-depot cities has both arcs used, that for non-depot sets of size 1 or 2 the arcs leaving the set are at least the arcs entering it, and that each non-depot city's in-flow is at least its out-flow minus 1. The proof gets the 2-cycle bound by contradiction using the two MTZ inequalities, gets the set balance by rewriting both cut flows as |S| minus the internal arcs and swapping the double sum, and gets the per-city bound from out-degree equal to 1 and nonnegativity of the arc variables.
lines:      66 (proof part 48)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_autruche_20261111_073032_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma compl_sum {n : ℕ} (S : Finset (Fin n)) (g : Fin n → ℤ)
  lemma nn {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n) : 0 ≤ v.x i j
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The cut: pairwise arc exclusion, degree balance on non-depot subsets of size 1 and 2, and per-city flow balance. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i < j →
      v.x i j + v.x j i ≤ 1) ∧
  (∀ S : Finset (Fin p.n), (S.card = 1 ∨ S.card = 2) → (∀ i ∈ S, i ≠ depot p) →
      (∑ i ∈ S, ∑ j ∈ (Finset.univ.filter (fun j : Fin p.n => j ∉ S)), v.x i j) ≥
      (∑ j ∈ S, ∑ i ∈ (Finset.univ.filter (fun i : Fin p.n => i ∉ S)), v.x i j)) ∧
  (∀ i : Fin p.n, i ≠ depot p →
      (∑ j ∈ (Finset.univ.filter (fun j : Fin p.n => j ≠ i)), v.x j i) ≥
      (∑ j ∈ (Finset.univ.filter (fun j : Fin p.n => j ≠ i)), v.x i j) - 1)

private lemma compl_sum {n : ℕ} (S : Finset (Fin n)) (g : Fin n → ℤ) :
    ∑ j ∈ (Finset.univ.filter (fun j : Fin n => j ∉ S)), g j = ∑ j, g j - ∑ j ∈ S, g j := by
  have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun j => j ∈ S) g
  have e : (Finset.univ.filter (fun j : Fin n => j ∈ S)) = S := by ext; simp
  rw [e] at h
  linarith

private lemma nn {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n) : 0 ≤ v.x i j := by
  rcases h.hx_bin i j with a | a <;> omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj hij
    have hne : i ≠ j := ne_of_lt hij
    by_contra hcon
    have hxij : v.x i j = 1 := by
      rcases h.hx_bin i j with a | a <;> rcases h.hx_bin j i with b | b <;> omega
    have hxji : v.x j i = 1 := by
      rcases h.hx_bin i j with a | a <;> rcases h.hx_bin j i with b | b <;> omega
    have h1 := h.hmtz i j hi hj hne
    have h2 := h.hmtz j i hj hi hne.symm
    rw [hxij] at h1
    rw [hxji] at h2
    omega
  · intro S _ _
    have hout : ∑ i ∈ S, ∑ j, v.x i j = S.card := by
      rw [Finset.sum_congr rfl (fun i _ => h.hout i)]; simp
    have hin : ∑ j ∈ S, ∑ i, v.x i j = S.card := by
      rw [Finset.sum_congr rfl (fun i _ => h.hin i)]; simp
    have e1 : ∑ i ∈ S, ∑ j ∈ (Finset.univ.filter (fun j : Fin p.n => j ∉ S)), v.x i j
        = S.card - ∑ i ∈ S, ∑ j ∈ S, v.x i j := by
      rw [Finset.sum_congr rfl (fun i _ => compl_sum S (fun j => v.x i j))]
      rw [Finset.sum_sub_distrib, hout]
    have e2 : ∑ j ∈ S, ∑ i ∈ (Finset.univ.filter (fun i : Fin p.n => i ∉ S)), v.x i j
        = S.card - ∑ j ∈ S, ∑ i ∈ S, v.x i j := by
      rw [Finset.sum_congr rfl (fun j _ => compl_sum S (fun i => v.x i j))]
      rw [Finset.sum_sub_distrib, hin]
    rw [ge_iff_le, e1, e2, Finset.sum_comm]
  · intro i _
    have h1 : ∑ j ∈ (Finset.univ.filter (fun j : Fin p.n => j ≠ i)), v.x i j ≤ ∑ j, v.x i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => nn h i k)
    have h2 : 0 ≤ ∑ j ∈ (Finset.univ.filter (fun j : Fin p.n => j ≠ i)), v.x j i :=
      Finset.sum_nonneg (fun k _ => nn h k i)
    have := h.hout i
    omega

end EvoCut.Tsp.CutProof
