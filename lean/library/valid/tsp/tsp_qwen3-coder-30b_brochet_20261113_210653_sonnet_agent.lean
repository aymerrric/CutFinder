/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_brochet_20261113_210653_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_brochet_20261113_210653_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut introduces a novel multi-path constraint that leverages the relationship between tour variables and the minimum number of edges needed to connect all cities. Instead of simply preventing reversals, it creates constraints that ensure any valid tour must contain at least a certain number of edges in specific configurations, effectively cutting off fractional solutions that would otherwise b...
families:   degree rows; 2-cycle elimination
labels:     degree lower bounds (out-degree and in-degree at least 1); 2-cycle elimination; assignment constraints (each city left once and entered once); MTZ-based subtour elimination for pairs
techniques: out-degree equality sum_j x_ij = 1 implies it is at least 1; in-degree equality sum_i x_ij = 1 implies it is at least 1; binary arc variables with a sum equal to 1 force every other arc out of that node to 0; two MTZ constraints on opposite arcs i->j and j->i give contradictory position orderings (u_j >= u_i + 1 and u_i >= u_j + 1); case split on whether the 2-cycle involves the depot, since MTZ is only imposed between non-depot cities; depot 2-cycle: choose a non-depot city k0 other than j with minimal MTZ position; the predecessor i of k0 is neither depot nor j (out-arcs of depot and j are used up), so MTZ gives u_k0 >= u_i + 1, contradicting minimality of u_k0; no self-loops (x_ii = 0) rule out i = k0 as predecessor
summary:    The cut states that every city has at least one outgoing and one incoming arc and that no two opposite arcs i->j and j->i are both used. The degree bounds follow directly from the equality assignment constraints, and the 2-cycle bound is proved by contradiction: for non-depot pairs the two MTZ inequalities contradict each other, and for a depot pair a minimum-MTZ-position argument on a third city yields a contradiction.
lines:      81 (proof part 68)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_brochet_20261113_210653_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma out_uniq (p : Params) (v : Vars p) (hf : Feasible p v) (a b c : Fin p.n)
  lemma depot_two (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.n)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The cut: every city has at least one outgoing and one incoming arc, and no pair of arcs i→j, j→i (i ≠ j) are both used. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i : Fin p.n, 1 ≤ ∑ j : Fin p.n, v.x i j) ∧
  (∀ j : Fin p.n, 1 ≤ ∑ i : Fin p.n, v.x i j) ∧
  (∀ i j : Fin p.n, i ≠ j → v.x i j + v.x j i ≤ 1)

private lemma out_uniq (p : Params) (v : Vars p) (hf : Feasible p v) (a b c : Fin p.n)
    (hbc : b ≠ c) (h : v.x a b = 1) : v.x a c = 0 := by
  have h1 : ∑ k ∈ ({b, c} : Finset (Fin p.n)), v.x a k ≤ ∑ k : Fin p.n, v.x a k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => by rcases hf.hx_bin a k with h | h <;> omega)
  rw [Finset.sum_pair hbc, hf.hout a] at h1
  rcases hf.hx_bin a c with h2 | h2 <;> omega

private lemma depot_two (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.n)
    (hj : j ≠ depot p) (h1 : v.x (depot p) j = 1) (h2 : v.x j (depot p) = 1) : False := by
  have hn := p.hn
  obtain ⟨k, hkd, hkj⟩ : ∃ k : Fin p.n, k ≠ depot p ∧ k ≠ j := by
    by_cases a : j = ⟨1, by omega⟩
    · exact ⟨⟨2, by omega⟩, by simp [depot, Fin.ext_iff], by rw [a]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨1, by omega⟩, by simp [depot, Fin.ext_iff], fun h => a h.symm⟩
  let S : Finset (Fin p.n) := Finset.univ.filter (fun k => k ≠ depot p ∧ k ≠ j)
  have hS : S.Nonempty := ⟨k, by simp [S, hkd, hkj]⟩
  obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image S v.u hS
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk0 hmin
  obtain ⟨hk0d, hk0j⟩ := hk0
  have : ∃ i, v.x i k0 = 1 := by
    by_contra hne
    push_neg at hne
    have : ∑ i : Fin p.n, v.x i k0 = 0 :=
      Finset.sum_eq_zero (fun i _ => by rcases hf.hx_bin i k0 with h | h <;> [exact h; exact absurd h (hne i)])
    have := hf.hin k0
    omega
  obtain ⟨i, hi⟩ := this
  have hid : i ≠ depot p := by
    rintro rfl
    have := out_uniq p v hf _ _ _ (Ne.symm hk0j) h1
    omega
  have hij : i ≠ j := by
    rintro rfl
    have := out_uniq p v hf _ _ _ (Ne.symm hk0d) h2
    omega
  have hik : i ≠ k0 := by
    rintro rfl
    have := hf.hx_self i
    omega
  have h3 := hf.hmtz i k0 hid hk0d hik
  have h4 := hmin i ⟨hid, hij⟩
  rw [hi] at h3
  omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf
  have hf : Feasible p v := hf
  refine ⟨fun i => le_of_eq (hf.hout i).symm, fun j => le_of_eq (hf.hin j).symm, ?_⟩
  intro i j hij
  by_contra hcon
  have hi := hf.hx_bin i j
  have hj := hf.hx_bin j i
  have h1 : v.x i j = 1 := by omega
  have h2 : v.x j i = 1 := by omega
  by_cases hid : i = depot p
  · subst hid
    exact depot_two p v hf j (Ne.symm hij) h1 h2
  by_cases hjd : j = depot p
  · subst hjd
    exact depot_two p v hf i hid h2 h1
  have a := hf.hmtz i j hid hjd hij
  have b := hf.hmtz j i hjd hid (Ne.symm hij)
  rw [h1] at a
  rw [h2] at b
  omega

end EvoCut.Tsp.CutProof
