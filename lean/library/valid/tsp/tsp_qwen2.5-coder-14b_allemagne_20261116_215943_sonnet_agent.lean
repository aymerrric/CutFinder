/- LIBRARY LABELS
name:       tsp_qwen2.5-coder-14b_allemagne_20261116_215943_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen2.5-coder-14b_allemagne_20261116_215943_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The new cut combines the subtour elimination aspect from Parent 1 and the preferred arcs concept from Parent 2. It introduces a stronger constraint that enforces the use of specific arcs while respecting the MTZ formulation. The cut is derived by analyzing the structure of optimal solutions and identifying arcs that are likely to be part of the optimal tour. The cut ensures that for every pair of ...
families:   2-cycle elimination
labels:     2-cycle elimination (subtour elimination of length 2); subtour elimination on node pairs excluding the depot; preferred/ordered 2-cycle constraints x_ij + x_ji <= 1 for i<j; backbone strong in/out arc-pair inequalities; depot out/in strict 2-cycle elimination
techniques: binary arc variables with x_ij = x_ji = 1 forced by negated bound; sum of binaries equal to 1 has one nonzero term, so other terms are zero; a node with in-degree 1 from j has no other incoming arc; a 2-cycle between non-depot nodes contradicts MTZ: u_i + 1 <= u_j and u_j + 1 <= u_i; when i is the depot, pick the non-{i,j} node k with maximal MTZ position; successor l of k is not i or j, so lies in the set and has position <= u_k, contradicting MTZ on arc k->l; j with index above i cannot be the depot, so only the case i = depot needs a separate argument; prove one seed inequality for i<j, then derive symmetric version by swapping and reuse it for all nine families
summary:    All nine families are the same 2-cycle inequality x_ij + x_ji <= 1 under different index conditions, so the proof establishes it once for i<j and extends to i>j by symmetry. For the seed, if both arcs were 1, MTZ constraints give an immediate contradiction when neither node is the depot; when i is the depot, the max-MTZ-position node k outside {i,j} has its unique successor l outside {i,j} with u_l <= u_k, contradicting the MTZ arc constraint.
lines:      140 (proof part 112)
prover:     sonnet agent   source: tsp_qwen2.5-coder-14b_allemagne_20261116_215943_sonnet_agent   added: 2026-12-05
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  def SeedCut (p : Params) (v : Vars p) : Prop
  lemma eq_zero_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
  lemma exists_one_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
  lemma seed_valid : formulation.ValidCut SeedCut
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The cut: every constraint family the Python code adds, with the same index conditions (city k is index k-1, so `i < j` on `Fin` matches `i < j` on cities). -/
def Cut (p : Params) (v : Vars p) : Prop :=
  -- subtour_elimination
  (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i ≠ j → v.x i j + v.x j i ≤ 1) ∧
  -- preferred_two_cycle (arcs i < j)
  (∀ i j : Fin p.n, i ≠ j → i < j → v.x i j + v.x j i ≤ 1) ∧
  -- preferred_two_cycle_reverse (arcs (j, i) with i < j, i.e. i > j)
  (∀ i j : Fin p.n, i ≠ j → j < i → v.x i j + v.x j i ≤ 1) ∧
  -- non_preferred_two_cycle (not in preferred arcs, i.e. not i < j)
  (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i ≠ j → ¬ (i < j) → v.x i j + v.x j i ≤ 1) ∧
  -- backbone_out_strong
  (∀ i j : Fin p.n, i ≠ j → i < j → j ≠ depot p → v.x i j + v.x j i ≤ 1) ∧
  -- backbone_in_strong
  (∀ i j : Fin p.n, i ≠ j → j < i → i ≠ depot p → v.x i j + v.x j i ≤ 1) ∧
  -- depot_out_strict
  (∀ i j : Fin p.n, i ≠ j → i = depot p → j ≠ depot p → v.x i j + v.x j i ≤ 1) ∧
  -- depot_in_strict
  (∀ i j : Fin p.n, i ≠ j → j = depot p → i ≠ depot p → v.x i j + v.x j i ≤ 1) ∧
  -- backbone_strong
  (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i ≠ j → v.x i j + v.x j i ≤ 1)

private def SeedCut (p : Params) (v : Vars p) : Prop :=
  ∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1

private lemma eq_zero_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
    (hsum : ∑ k, f k = 1) {a b : Fin n} (hab : a ≠ b) (ha : f a = 1) : f b = 0 := by
  rcases hbin b with hb | hb
  · exact hb
  · exfalso
    have hnn : ∀ k : Fin n, 0 ≤ f k := fun k => by rcases hbin k with h | h <;> omega
    have hle : ∑ k ∈ ({a, b} : Finset (Fin n)), f k ≤ ∑ k, f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hnn k)
    rw [Finset.sum_pair hab] at hle
    omega

private lemma exists_one_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
    (hsum : ∑ k, f k = 1) : ∃ k, f k = 1 := by
  by_contra hne
  push_neg at hne
  have hzero : ∑ k, f k = 0 := Finset.sum_eq_zero (fun k _ => (hbin k).resolve_right (hne k))
  omega

private lemma seed_valid : formulation.ValidCut SeedCut := by
  intro p v h i j hij
  by_contra hcon
  have hxij : v.x i j = 1 := by
    rcases h.hx_bin i j with a | a <;> rcases h.hx_bin j i with b | b <;> omega
  have hxji : v.x j i = 1 := by
    rcases h.hx_bin i j with a | a <;> rcases h.hx_bin j i with b | b <;> omega
  have hne : i ≠ j := ne_of_lt hij
  have hj : j ≠ depot p := by
    intro e
    have h0 : j.val = 0 := by rw [e]; rfl
    have hlt : i.val < j.val := hij
    omega
  by_cases hi : i = depot p
  · let S : Finset (Fin p.n) := univ.filter (fun k => k ≠ i ∧ k ≠ j)
    have hS : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : (univ : Finset (Fin p.n)) ⊆ {i, j} := by
        intro k _
        by_contra hk
        have hkS : k ∈ S := by
          simp only [mem_insert, mem_singleton, not_or] at hk
          simp only [S, mem_filter, mem_univ, true_and]
          exact hk
        rw [hempty] at hkS
        exact absurd hkS (Finset.notMem_empty k)
      have hcard := Finset.card_le_card hsub
      have htwo : ({i, j} : Finset (Fin p.n)).card ≤ 2 := Finset.card_le_two
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      have := p.hn
      omega
    obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S v.u hS
    have hk : k ≠ i ∧ k ≠ j := by
      simp only [S, mem_filter, mem_univ, true_and] at hkS
      exact hkS
    obtain ⟨l, hl⟩ := exists_one_of_sum_one (h.hx_bin k) (h.hout k)
    have hlk : l ≠ k := by
      intro e
      rw [e] at hl
      have := h.hx_self k
      omega
    have hki : v.x k i = 0 :=
      eq_zero_of_sum_one (f := fun a => v.x a i) (fun a => h.hx_bin a i) (h.hin i)
        (a := j) (b := k) (Ne.symm hk.2) hxji
    have hkj : v.x k j = 0 :=
      eq_zero_of_sum_one (f := fun a => v.x a j) (fun a => h.hx_bin a j) (h.hin j)
        (a := i) (b := k) (Ne.symm hk.1) hxij
    have hli : l ≠ i := by
      intro e
      rw [e] at hl
      omega
    have hlj : l ≠ j := by
      intro e
      rw [e] at hl
      omega
    have hlS : l ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and]
      exact ⟨hli, hlj⟩
    have hmax : v.u l ≤ v.u k := hkmax l hlS
    have hkd : k ≠ depot p := by rw [← hi]; exact hk.1
    have hld : l ≠ depot p := by rw [← hi]; exact hli
    have hm := h.hmtz k l hkd hld (Ne.symm hlk)
    rw [hl] at hm
    omega
  · have h1 := h.hmtz i j hi hj hne
    have h2 := h.hmtz j i hj hi hne.symm
    rw [hxij] at h1
    rw [hxji] at h2
    omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have key : ∀ i j : Fin p.n, i ≠ j → v.x i j + v.x j i ≤ 1 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact seed_valid p v h i j hl
    · have := seed_valid p v h j i hl
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j _ _ hij; exact key i j hij
  · intro i j hij _; exact key i j hij
  · intro i j hij _; exact key i j hij
  · intro i j _ _ hij _; exact key i j hij
  · intro i j hij _ _; exact key i j hij
  · intro i j hij _ _; exact key i j hij
  · intro i j hij _ _; exact key i j hij
  · intro i j hij _ _; exact key i j hij
  · intro i j _ _ hij; exact key i j hij

end EvoCut.Tsp.CutProof
