/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_loriol_20261110_075439_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_loriol_20261110_075439_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This complementary cut combines the best aspects of both parents by using a hybrid approach that maintains the 2-cycle elimination constraint while introducing a novel lifting coefficient. Unlike Parent 1's overly aggressive (n-0.5) coefficient that could cause numerical issues, and Parent 2's conservative (n-2) coefficient that provides weak bounds, this cut uses a balanced coefficient of (n-1.5)...
families:   2-cycle elimination; lifted MTZ; depot position bounds
labels:     2-cycle elimination; hybrid MTZ-type inequality with coefficient n - 1.5; lifted MTZ bounds; MTZ position bounds with depot at position 1
techniques: binary variable has value 0 or 1, so case split on x[i,j]; sum of binaries equal to 1 has one nonzero term, so any other entry is zero; MTZ positions strictly increase along an arc between non-depot nodes; two opposite arcs between non-depot nodes give contradictory MTZ inequalities; a depot 2-cycle is impossible when n >= 4: take the non-depot node with maximum position outside the 2-cycle, its successor must lie outside {depot, j} and contradict maximality; node positions lie in [2, n] for non-depot nodes and the depot has position 1; when x[i,j]=0 the cut follows from position bounds u_i <= n and u_j >= 2; when x[i,j]=1 the cut follows from u_i - u_j <= -1 given by the MTZ constraint
summary:    The cut states x[i,j] + x[j,i] <= 1 for i<j, and u_i - u_j + (n - 3/2) x[i,j] <= n - 3/2 for every pair i<j including the depot. The proof splits on binary values of the arc variables, using MTZ constraints and position bounds for the non-depot cases, and for the depot 2-cycle derives a contradiction by considering the non-depot node of maximum position outside the cycle and its unique successor.
lines:      122 (proof part 109)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_loriol_20261110_075439_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma one_other {n : ℕ} (f : Fin n → ℤ) (hb : ∀ i, f i = 0 ∨ f i = 1)
  lemma exists_one {n : ℕ} (f : Fin n → ℤ) (hb : ∀ i, f i = 0 ∨ f i = 1)
  lemma two_cycle (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.n)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The Python cut: 2-cycle elimination `x[i,j] + x[j,i] ≤ 1` for `i < j`, and the hybrid MTZ-type inequality with coefficient `n - 1.5` for every pair `i < j`, depot included. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ i j : Fin p.n, i < j →
    (v.u i : ℝ) - (v.u j : ℝ) + ((p.n : ℝ) - 3 / 2) * (v.x i j : ℝ) ≤ (p.n : ℝ) - 3 / 2)

private lemma one_other {n : ℕ} (f : Fin n → ℤ) (hb : ∀ i, f i = 0 ∨ f i = 1)
    (hs : ∑ i, f i = 1) (a b : Fin n) (hab : b ≠ a) (ha : f a = 1) : f b = 0 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := f) (s := {a, b}) (t := Finset.univ)
    (Finset.subset_univ _) (fun i _ _ => by rcases hb i with h | h <;> omega)
  rw [Finset.sum_pair (Ne.symm hab)] at h
  rcases hb b with h2 | h2 <;> omega

private lemma exists_one {n : ℕ} (f : Fin n → ℤ) (hb : ∀ i, f i = 0 ∨ f i = 1)
    (hs : ∑ i, f i = 1) : ∃ m, f m = 1 := by
  by_contra h
  push_neg at h
  have : ∀ i, f i = 0 := fun i => by
    rcases hb i with h0 | h0
    · exact h0
    · exact absurd h0 (h i)
  simp [this] at hs

private lemma two_cycle (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.n)
    (hj : j ≠ depot p) (h1 : v.x (depot p) j = 1) (h2 : v.x j (depot p) = 1) : False := by
  have hn := p.hn
  obtain ⟨k0, hk0d, hk0j⟩ : ∃ k : Fin p.n, k ≠ depot p ∧ k ≠ j := by
    by_contra h
    push_neg at h
    have hc := Finset.card_le_card (s := Finset.univ) (t := {depot p, j}) (by
      intro k _
      by_cases hk : k = depot p
      · simp [hk]
      · simp [h k hk])
    have := Finset.card_insert_le (depot p) ({j} : Finset (Fin p.n))
    simp at hc this
    omega
  let S : Finset (Fin p.n) := Finset.univ.filter (fun k => k ≠ depot p ∧ k ≠ j)
  have hne : S.Nonempty := ⟨k0, by simp [S, hk0d, hk0j]⟩
  obtain ⟨k, hkS, hmax⟩ := Finset.exists_max_image S v.u hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hkS hmax
  obtain ⟨m, hm⟩ := exists_one (fun m => v.x k m) (fun m => hf.hx_bin k m) (hf.hout k)
  have hmk : m ≠ k := by
    rintro rfl
    have := hf.hx_self m
    omega
  have hmd : m ≠ depot p := by
    rintro rfl
    have := one_other (fun i => v.x i (depot p)) (fun i => hf.hx_bin i _) (hf.hin _) j k
      hkS.2 h2
    simp only at this
    omega
  have hmj : m ≠ j := by
    rintro rfl
    have := one_other (fun i => v.x i m) (fun i => hf.hx_bin i _) (hf.hin _) (depot p) k
      hkS.1 h1
    simp only at this
    omega
  have hmtz := hf.hmtz k m hkS.1 hmd (Ne.symm hmk)
  have := hmax m ⟨hmd, hmj⟩
  rw [hm] at hmtz
  omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf
  have hn := p.hn
  have hnR : (4 : ℝ) ≤ p.n := by exact_mod_cast hn
  have hd : ∀ j : Fin p.n, j ≠ depot p → ∀ i : Fin p.n, i < j → True := fun _ _ _ _ => trivial
  have hnd : ∀ i j : Fin p.n, i < j → j ≠ depot p := by
    intro i j hij hj
    have : (depot p).val = 0 := rfl
    rw [hj] at hij
    simp [Fin.lt_def, this] at hij
  constructor
  · intro i j hij
    have hj := hnd i j hij
    by_cases hi : i = depot p
    · subst hi
      rcases hf.hx_bin (depot p) j with h1 | h1 <;> rcases hf.hx_bin j (depot p) with h2 | h2
      all_goals first | omega | exact (two_cycle p v hf j hj h1 h2).elim
    · have a := hf.hmtz i j hi hj (ne_of_lt hij)
      have b := hf.hmtz j i hj hi (ne_of_gt hij)
      rcases hf.hx_bin i j with h1 | h1 <;> rcases hf.hx_bin j i with h2 | h2
      all_goals (simp only [h1, h2] at a b ⊢; omega)
  · intro i j hij
    have hj := hnd i j hij
    have hu := hf.hu_hi j hj
    have hl := hf.hu_lo j hj
    by_cases hi : i = depot p
    · subst hi
      have := hf.hu_depot
      rcases hf.hx_bin (depot p) j with h1 | h1
      · rw [h1]; push_cast
        have : (v.u (depot p) : ℝ) = 1 := by exact_mod_cast hf.hu_depot
        have : (2 : ℝ) ≤ v.u j := by exact_mod_cast hl
        have : (v.u j : ℝ) ≤ p.n := by exact_mod_cast hu
        linarith
      · rw [h1]; push_cast
        have : (v.u (depot p) : ℝ) = 1 := by exact_mod_cast hf.hu_depot
        have : (2 : ℝ) ≤ v.u j := by exact_mod_cast hl
        linarith
    · have a := hf.hmtz i j hi hj (ne_of_lt hij)
      have hiu := hf.hu_hi i hi
      have hil := hf.hu_lo i hi
      rcases hf.hx_bin i j with h1 | h1
      · rw [h1]; push_cast
        have : (v.u i : ℝ) ≤ p.n := by exact_mod_cast hiu
        have : (2 : ℝ) ≤ v.u j := by exact_mod_cast hl
        linarith
      · rw [h1] at a
        rw [h1]; push_cast
        have : (v.u i : ℝ) - v.u j ≤ -1 := by
          have : v.u i - v.u j ≤ -1 := by omega
          exact_mod_cast this
        linarith
