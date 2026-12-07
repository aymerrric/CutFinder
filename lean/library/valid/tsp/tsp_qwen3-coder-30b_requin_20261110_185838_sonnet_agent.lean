/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_requin_20261110_185838_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_requin_20261110_185838_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This improved cut strengthens the hybrid approach by adding a more targeted MTZ-based constraint that specifically prevents the formation of 2-cycles while maintaining the ordering requirements. The new constraint directly enforces that if both directions of an arc are selected (creating a 2-cycle), then the ordering variables must satisfy contradictory MTZ constraints, which is impossible. This c...
families:   2-cycle elimination; lifted MTZ; depot position bounds
labels:     2-cycle elimination (x_ij + x_ji <= 1); MTZ subtour elimination constraints on non-depot arcs; lifted MTZ bounds (Desrochers-Laporte style) for arcs with both directions; arc-pair packing inequality
techniques: sum of binaries equal to 1 has one nonzero term (at most one entry is 1); sum of binaries equal to 1 has some entry equal to 1 (existence of successor); a 2-cycle between i and j forces both arcs to 1 and contradicts in-degree/out-degree equalities for other nodes; pick the non-pair node with maximal MTZ position and follow its successor to get an MTZ contradiction; MTZ constraint with x=1 on both arcs gives u_i - u_j + n <= n-1 and u_j - u_i + n <= n-1, which sum to a contradiction for non-depot pair; case split on whether the smaller index is the depot, using depot index 0 so j is never the depot; case split on binary x_ij and apply the MTZ inequality with omega/linear arithmetic; bounds 1 <= u_k <= n (depot fixed at 1) plus 2-cycle cut and nonlinear arithmetic to derive the lifted inequality
summary:    The cut combines the 2-cycle inequality x_ij + x_ji <= 1, the MTZ inequality on non-depot pairs, and a lifted MTZ inequality with both arc variables and coefficient n. The proof first shows 2-cycles are impossible (a depot-involving pair is excluded via the max-position node's successor and degree equalities; a non-depot pair via adding the two MTZ constraints), then derives the MTZ cut by splitting on binary x_ij and the lifted cut from the 2-cycle bound plus the bounds 1 <= u <= n via nlinarith.
lines:      129 (proof part 114)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_requin_20261110_185838_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma eq_zero_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
  lemma exists_one_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
  lemma seed (p : Params) (v : Vars p) (h : Feasible p v)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The three constraint families the Python code adds, with city k written as index k - 1 and `i < j` kept as in the loops. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ i j : Fin p.n, i < j → i ≠ depot p → j ≠ depot p →
    v.u i - v.u j + (p.n : ℤ) * v.x i j ≤ (p.n : ℤ) - 1) ∧
  (∀ i j : Fin p.n, i < j →
    v.u i - v.u j + (p.n : ℤ) * v.x i j + (p.n : ℤ) * v.x j i ≤ 2 * (p.n : ℤ) - 1)

/-- In a 0/1 family that sums to 1, at most one entry is 1. -/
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

/-- In a 0/1 family that sums to 1, some entry is 1. -/
private lemma exists_one_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
    (hsum : ∑ k, f k = 1) : ∃ k, f k = 1 := by
  by_contra hne
  push_neg at hne
  have hzero : ∑ k, f k = 0 := Finset.sum_eq_zero (fun k _ => (hbin k).resolve_right (hne k))
  omega

private lemma seed (p : Params) (v : Vars p) (h : Feasible p v) :
    ∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1 := by
  intro i j hij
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
  have hs := seed p v h
  refine ⟨hs, fun i j hij hi hj => ?_, fun i j hij => ?_⟩
  · have hne : i ≠ j := ne_of_lt hij
    have := h.hmtz i j hi hj hne
    rcases h.hx_bin i j with a | a <;> omega
  · have h1 := hs i j hij
    have hle : ∀ k, v.u k ≤ (p.n : ℤ) := fun k => by
      by_cases hk : k = depot p
      · rw [hk, h.hu_depot]; have := p.hn; omega
      · exact h.hu_hi k hk
    have hge : ∀ k, 1 ≤ v.u k := fun k => by
      by_cases hk : k = depot p
      · rw [hk, h.hu_depot]
      · have := h.hu_lo k hk; omega
    have := hle i
    have := hge j
    have hn : (0:ℤ) ≤ p.n := by positivity
    nlinarith

end EvoCut.Tsp.CutProof
