/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_albatros_20261111_003335_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_albatros_20261111_003335_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut combines the best aspects of both parents by creating a hybrid constraint that enforces 2-cycle elimination while applying MTZ lifting only in strategic locations. Unlike the parents which apply lifting universally or focus on specific pairs, this approach introduces a novel "critical pair" detection mechanism that identifies the most harmful subtour structures and strengthens them select...
families:   2-cycle elimination; lifted MTZ; depot position bounds
labels:     2-cycle elimination; hybrid MTZ lifting (lifted MTZ with reverse-arc term); MTZ position bounds linked to arc variables
techniques: sum of binaries equal to 1 has one nonzero term (other terms are zero); a 2-cycle between the depot and a node j forces all other arcs at both to be zero; a depot-j 2-cycle leaves the remaining nodes with a closed subtour contradicting MTZ; summing MTZ differences x_ik(u_k - u_i) over the remaining nodes telescopes to zero while each node contributes at least 1; two-cycle between non-depot nodes i and j gives contradictory MTZ inequalities u_j >= u_i+1 and u_i >= u_j+1; i < j implies j is not the depot; case split on binary values of x i j and x j i with position bounds 1 <= u <= n; linear and nonlinear arithmetic (omega, linarith, nlinarith) closing each case
summary:    The cut states that x i j + x j i ≤ 1 for i<j, and that u i - u j ≤ n(1 - x i j) - 1 + (n-2)(1 - x j i), a lifted MTZ constraint using the reverse arc. The proof first rules out 2-cycles (via MTZ contradiction for non-depot pairs and a summation/telescoping argument for depot pairs), then splits on the four binary values of x i j and x j i, using position bounds and the original MTZ constraint to close each case.
lines:      155 (proof part 142)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_albatros_20261111_003335_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma one_zero {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℤ) (h0 : ∀ i, 0 ≤ f i)
  lemma cycle_depot (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.n)
  lemma not_depot_of_lt (p : Params) (i j : Fin p.n) (hij : i < j) : j ≠ depot p
  lemma two_cycle (p : Params) (v : Vars p) (hf : Feasible p v) (i j : Fin p.n) (hij : i < j)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The cut: 2-cycle elimination `x i j + x j i ≤ 1` for `i < j`, and the hybrid MTZ lifting `u i - u j ≤ n (1 - x i j) - 1 + (n - 2) (1 - x j i)` for every pair `i < j`. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ i j : Fin p.n, i < j →
    v.u i - v.u j ≤ (p.n : ℤ) * (1 - v.x i j) - 1 + ((p.n : ℤ) - 2) * (1 - v.x j i))

private lemma one_zero {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℤ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∑ i, f i = 1) (a c : α) (ha : f a = 1) (hc : c ≠ a) : f c = 0 := by
  have h : ∑ i ∈ ({a, c} : Finset α), f i ≤ ∑ i, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => h0 i)
  rw [Finset.sum_pair hc.symm] at h
  have := h0 c
  omega

private lemma cycle_depot (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.n)
    (hj : j ≠ depot p) (h1 : v.x (depot p) j = 1) (h2 : v.x j (depot p) = 1) : False := by
  have nn : ∀ i k, 0 ≤ v.x i k := fun i k => by rcases hf.hx_bin i k with h | h <;> omega
  have z1 : ∀ i, i ≠ j → v.x i (depot p) = 0 := fun i hi =>
    one_zero (fun i => v.x i (depot p)) (fun i => nn i _) (hf.hin (depot p)) j i h2 hi
  have z2 : ∀ i, i ≠ depot p → v.x i j = 0 := fun i hi =>
    one_zero (fun i => v.x i j) (fun i => nn i _) (hf.hin j) (depot p) i h1 hi
  have z3 : ∀ k, k ≠ j → v.x (depot p) k = 0 := fun k hk =>
    one_zero (fun k => v.x (depot p) k) (fun k => nn _ k) (hf.hout (depot p)) j k h1 hk
  have z4 : ∀ k, k ≠ depot p → v.x j k = 0 := fun k hk =>
    one_zero (fun k => v.x j k) (fun k => nn _ k) (hf.hout j) (depot p) k h2 hk
  let S : Finset (Fin p.n) := (Finset.univ.erase (depot p)).erase j
  have memS : ∀ i, i ∈ S ↔ i ≠ j ∧ i ≠ depot p := by
    intro i; simp [S]
  have lower : ∀ i ∈ S, ∀ k, v.x i k ≤ v.x i k * (v.u k - v.u i) := by
    intro i hi k
    rcases hf.hx_bin i k with h | h
    · rw [h]; simp
    · have hk : k ≠ i := by
        rintro rfl
        have := hf.hx_self k
        omega
      have hkd : k ≠ depot p := fun e => by
        have := z1 i ((memS i).1 hi).1
        rw [e] at h; omega
      have hkj : k ≠ j := fun e => by
        have := z2 i ((memS i).1 hi).2
        rw [e] at h; omega
      have := hf.hmtz i k ((memS i).1 hi).2 hkd hk.symm
      rw [h] at this ⊢
      linarith
  have e1 : ∀ i ∈ S, ∑ k, v.x i k * (v.u k - v.u i) = ∑ k, v.x i k * v.u k - v.u i := by
    intro i _
    have : ∑ k, v.x i k * (v.u k - v.u i) = ∑ k, v.x i k * v.u k - (∑ k, v.x i k) * v.u i := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [this, hf.hout i]; ring
  have e2 : ∀ k, ∑ i ∈ S, v.x i k * v.u k = if k ∈ S then v.u k else 0 := by
    intro k
    rw [← Finset.sum_mul]
    by_cases hk : k ∈ S
    · rw [if_pos hk]
      have : ∑ i ∈ S, v.x i k = ∑ i, v.x i k := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        rw [memS] at hi
        have hk' := (memS k).1 hk
        by_cases hij : i = j
        · subst hij; exact z4 k hk'.2
        · have hid : i = depot p := by by_contra h; exact hi ⟨hij, h⟩
          subst hid; exact z3 k hk'.1
      rw [this, hf.hin k]; ring
    · rw [if_neg hk]
      have : ∑ i ∈ S, v.x i k = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hi' := (memS i).1 hi
        by_cases hkj : k = j
        · subst hkj; exact z2 i hi'.2
        · have hkd : k = depot p := by by_contra h; exact hk ((memS k).2 ⟨hkj, h⟩)
          subst hkd; exact z1 i hi'.1
      rw [this]; ring
  have key : ∑ i ∈ S, ∑ k, v.x i k * (v.u k - v.u i) = 0 := by
    rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, Finset.sum_comm]
    simp_rw [e2]
    rw [Finset.sum_ite_mem]
    simp
  have low : ∑ i ∈ S, (1 : ℤ) ≤ ∑ i ∈ S, ∑ k, v.x i k * (v.u k - v.u i) := by
    apply Finset.sum_le_sum
    intro i hi
    calc (1 : ℤ) = ∑ k, v.x i k := (hf.hout i).symm
      _ ≤ _ := Finset.sum_le_sum (fun k _ => lower i hi k)
  have hcard : 0 < S.card := by
    have : S.card = p.n - 2 := by
      simp [S, Finset.card_erase_of_mem, hj]
      omega
    have := p.hn
    omega
  rw [key, Finset.sum_const] at low
  have : (S.card : ℤ) ≤ 0 := by simpa using low
  omega

private lemma not_depot_of_lt (p : Params) (i j : Fin p.n) (hij : i < j) : j ≠ depot p := by
  intro e
  have : (depot p) ≤ i := by rw [Fin.le_def]; simp [depot]
  rw [e] at hij
  exact absurd hij (not_lt.2 this)

private lemma two_cycle (p : Params) (v : Vars p) (hf : Feasible p v) (i j : Fin p.n) (hij : i < j) :
    v.x i j + v.x j i ≤ 1 := by
  rcases hf.hx_bin i j with h1 | h1
  · rcases hf.hx_bin j i with h2 | h2 <;> omega
  · rcases hf.hx_bin j i with h2 | h2
    · omega
    · exfalso
      have hjd := not_depot_of_lt p i j hij
      by_cases hid : i = depot p
      · subst hid
        exact cycle_depot p v hf j hjd h1 h2
      · have a := hf.hmtz i j hid hjd (ne_of_lt hij)
        have b := hf.hmtz j i hjd hid (ne_of_lt hij).symm
        rw [h1] at a
        rw [h2] at b
        linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf
  refine ⟨fun i j hij => two_cycle p v hf i j hij, fun i j hij => ?_⟩
  have hjd := not_depot_of_lt p i j hij
  have hc := two_cycle p v hf i j hij
  have hn := p.hn
  have hlo := hf.hu_lo j hjd
  have hb1 := hf.hx_bin i j
  have hb2 := hf.hx_bin j i
  have hui : v.u i ≤ p.n := by
    by_cases hid : i = depot p
    · rw [hid, hf.hu_depot]; omega
    · exact hf.hu_hi i hid
  have hui2 : 1 ≤ v.u i := by
    by_cases hid : i = depot p
    · rw [hid, hf.hu_depot]
    · have := hf.hu_lo i hid; omega
  have hjh := hf.hu_hi j hjd
  rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2
  · rw [h1, h2]; nlinarith
  · rw [h1, h2]; nlinarith
  · rw [h1, h2]
    by_cases hid : i = depot p
    · rw [hid, hf.hu_depot]; nlinarith
    · have := hf.hmtz i j hid hjd (ne_of_lt hij)
      rw [h1] at this; nlinarith
  · omega

end EvoCut.Tsp.CutProof
