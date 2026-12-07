/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_saumon_20261110_014027_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_saumon_20261110_014027_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       I will create a hybrid cut that takes the structural approach of Parent 1 (2-cycle elimination) but incorporates the numerical strengthening from Parent 2 using MTZ variables. The resulting cut will be a more robust version that combines both the basic 2-cycle constraint with an enhanced MTZ strengthening term, which should provide better separation while maintaining validity across all instances.
families:   2-cycle elimination; lifted MTZ; depot position bounds
labels:     2-cycle elimination (subtour elimination on node pairs); strengthened (lifted) MTZ precedence constraints for i < j; MTZ position-variable bounds lifting (Desrochers-Laporte style)
techniques: binary variables with x_ij + x_ji > 1 force both arcs to equal 1; sum of binaries equal to 1 has exactly one nonzero term, so other terms are zero; a 2-cycle with the depot is impossible because the other node set has a node with maximal MTZ position; pick the non-depot node of maximal u outside the 2-cycle and follow its outgoing arc to get a contradiction with MTZ; two opposite MTZ inequalities on a 2-cycle between non-depot cities sum to a contradiction; case split on binary x_ij and use the u lower and upper bounds with MTZ to derive the lifted inequality; j = depot is impossible when i < j since depot has index 0; counting argument: a set with at least 3 nodes minus two has a remaining node
summary:    The cut states that x_ij + x_ji ≤ 1 for i<j, and that the MTZ constraint is strengthened with coefficient n-1 on x_ij, giving u_i - u_j + (n-1)x_ij ≤ n-2 for non-depot i<j. The 2-cycle part is proved by contradiction (both arcs equal 1, then either two MTZ inequalities clash or, if i is the depot, the node of maximal u outside the cycle must leave to another node, violating MTZ), while the strengthened MTZ follows by case-splitting on the binary x_ij and applying the u bounds with the original MTZ constraint via omega.
lines:      123 (proof part 110)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_saumon_20261110_014027_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma eq_zero_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
  lemma exists_one_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
  lemma two_cycle {p : Params} {v : Vars p} (h : Feasible p v)
  lemma strong_mtz {p : Params} {v : Vars p} (h : Feasible p v)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The two added families: 2-cycle elimination for i < j, and the strengthened MTZ for i < j with neither city the depot. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ i j : Fin p.n, i < j → i ≠ depot p → j ≠ depot p →
    v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j ≤ (p.n : ℤ) - 2)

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

private lemma two_cycle {p : Params} {v : Vars p} (h : Feasible p v) :
    ∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1 := by
  intro i j hij
  by_contra hcon
  have hxij : v.x i j = 1 := by
    rcases h.hx_bin i j with a | a <;> rcases h.hx_bin j i with b | b <;> omega
  have hxji : v.x j i = 1 := by
    rcases h.hx_bin i j with a | a <;> rcases h.hx_bin j i with b | b <;> omega
  have hne : i ≠ j := by
    intro e
    rw [e] at hij
    exact lt_irrefl _ hij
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

private lemma strong_mtz {p : Params} {v : Vars p} (h : Feasible p v) :
    ∀ i j : Fin p.n, i < j → i ≠ depot p → j ≠ depot p →
    v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j ≤ (p.n : ℤ) - 2 := by
  intro i j hij hi hj
  have hne : i ≠ j := ne_of_lt hij
  have h1 := h.hmtz i j hi hj hne
  have h2 := h.hu_lo i hi
  have h3 := h.hu_hi j hj
  have h4 := h.hu_hi i hi
  have h5 := h.hu_lo j hj
  rcases h.hx_bin i j with a | a <;> rw [a] at h1 ⊢ <;> omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  exact ⟨two_cycle h, strong_mtz h⟩

end EvoCut.Tsp.CutProof
