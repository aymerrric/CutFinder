/- LIBRARY LABELS
name:       tsp_sonnet-sample-hidden_faisan_20261123_000750_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_sonnet-sample-hidden_faisan_20261123_000750_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This is an ATSP with MTZ ordering constraints, which are weak. I replace them with the lifted MTZ constraints of Desrochers and Laporte, adapted to u in [2, n] for i ≠ 1: u_i - u_j + (n-1)x_ij + (n-3)x_ji <= n-2. The constraint holds for every tour with u as positions. If x_ij=1, then u_j=u_i+1 and x_ji=0, giving n-2. If x_ji=1, then u_i=u_j+1 and x_ij=0, giving 1+n-3 = n-2. If neither arc is used...
families:   2-cycle elimination; depot position bounds
labels:     2-cycle elimination; lifted MTZ bounds; MTZ precedence on arc pairs (Desrochers-Laporte lifting); pairwise subtour elimination of length 2
techniques: MTZ slack of each arc is nonnegative (including shifted slack on arcs entering the depot); summing arc slacks over all arcs gives zero using in-degree and out-degree equal to 1; sum of nonnegative terms equal to zero forces each term to zero, so every used arc raises u by exactly 1; arc into a non-depot city has x = 0 or u_j = u_i + 1; arc out of depot forces u = 2 and arc into depot forces u = n; a 2-cycle between non-depot cities would need u_j = u_i + 1 and u_i = u_j + 1, a contradiction; a 2-cycle through the depot would need u = 2 and u = n, impossible when n > 2; case split on the binary values of x_ij and x_ji, then linear arithmetic with u bounds 2 <= u <= n
summary:    The cut says that for n > 2, x_ij + x_ji <= 1 for every pair of cities, and that the lifted MTZ inequality u_i - u_j + (n-1) x_ij + (n-3) x_ji <= n-2 holds for all distinct non-depot cities. The proof shows that the MTZ slacks sum to zero by degree constraints, so every chosen arc raises u by exactly 1 (u = 2 after the depot, u = n before it), and then a case split on the binary x_ij, x_ji with linear arithmetic gives both cuts.
lines:      146 (proof part 132)
prover:     sonnet agent   source: tsp_sonnet-sample-hidden_faisan_20261123_000750_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma exists_one_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
  def gap (p : Params) (v : Vars p) (i j : Fin p.n) : ℤ
  lemma gap_nonneg {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma gap_sum {p : Params} {v : Vars p} (h : Feasible p v)
  lemma gap_zero {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma after_depot {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma before_depot {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma step {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma ne_depot_of_lt {p : Params} {i j : Fin p.n} (hij : i < j) : j ≠ depot p
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The pairwise 2-cycle cuts and the lifted MTZ cuts, both added by the Python code only when n > 2. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  2 < p.n →
    (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
    (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i ≠ j →
      v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j + ((p.n : ℤ) - 3) * v.x j i ≤ (p.n : ℤ) - 2)

private lemma exists_one_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
    (hsum : ∑ k, f k = 1) : ∃ k, f k = 1 := by
  by_contra hne
  push_neg at hne
  have hzero : ∑ k, f k = 0 := Finset.sum_eq_zero (fun k _ => (hbin k).resolve_right (hne k))
  omega

/-- The slack of arc `(i, j)`, shifted by `n` on the arcs that enter the depot. -/
private def gap (p : Params) (v : Vars p) (i j : Fin p.n) : ℤ :=
  v.x i j * (v.u j - v.u i - 1) + (if j = depot p then (p.n : ℤ) * v.x i j else 0)

private lemma gap_nonneg {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n) :
    0 ≤ gap p v i j := by
  unfold gap
  by_cases hij : i = j
  · subst hij
    rw [h.hx_self]
    simp
  by_cases hj : j = depot p
  · subst hj
    have := h.hu_hi i hij
    rw [if_pos rfl, h.hu_depot]
    rcases h.hx_bin i (depot p) with a | a <;> rw [a] <;> omega
  · rw [if_neg hj]
    by_cases hi : i = depot p
    · subst hi
      have := h.hu_lo j hj
      rw [h.hu_depot]
      rcases h.hx_bin (depot p) j with a | a <;> rw [a] <;> omega
    · have := h.hmtz i j hi hj hij
      rcases h.hx_bin i j with a | a <;> rw [a] at this ⊢ <;> omega

private lemma gap_sum {p : Params} {v : Vars p} (h : Feasible p v) :
    ∑ i, ∑ j, gap p v i j = 0 := by
  have hrow : ∀ i, ∑ j, gap p v i j =
      (∑ j, v.x i j * v.u j) - v.u i - 1 + (p.n : ℤ) * v.x i (depot p) := by
    intro i
    have e1 : ∑ j, gap p v i j = ∑ j, v.x i j * v.u j - v.u i * ∑ j, v.x i j
        - ∑ j, v.x i j + ∑ j, (if j = depot p then (p.n : ℤ) * v.x i j else 0) := by
      simp only [gap, sum_add_distrib, mul_sum, ← sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro j _
      ring
    rw [e1, h.hout i, Finset.sum_ite_eq']
    simp
  rw [sum_congr rfl (fun i _ => hrow i)]
  have hswap : ∑ i, ∑ j, v.x i j * v.u j = ∑ j, v.u j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul, h.hin j, one_mul]
  have hd : ∑ i, (p.n : ℤ) * v.x i (depot p) = p.n := by rw [← mul_sum, h.hin, mul_one]
  simp only [sum_add_distrib, sum_sub_distrib, hswap, hd, sum_const, card_univ,
    Fintype.card_fin]
  simp

private lemma gap_zero {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n) :
    gap p v i j = 0 := by
  have h0 := gap_sum h
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => gap_nonneg h i j))] at h0
  have h1 := h0 i (mem_univ _)
  rw [sum_eq_zero_iff_of_nonneg (fun j _ => gap_nonneg h i j)] at h1
  exact h1 j (mem_univ _)

/-- Right after the depot: `u = 2`. -/
private lemma after_depot {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
    (hi : i ≠ depot p) : v.x (depot p) i = 0 ∨ v.u i = 2 := by
  rcases h.hx_bin (depot p) i with a | a
  · exact Or.inl a
  · right
    have := gap_zero h (depot p) i
    unfold gap at this
    rw [if_neg hi, a, h.hu_depot] at this
    omega

/-- Right before the depot: `u = n`. -/
private lemma before_depot {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
    (_hi : i ≠ depot p) : v.x i (depot p) = 0 ∨ v.u i = p.n := by
  rcases h.hx_bin i (depot p) with a | a
  · exact Or.inl a
  · right
    have := gap_zero h i (depot p)
    unfold gap at this
    rw [if_pos rfl, a, h.hu_depot] at this
    omega

/-- An arc into a city other than the depot raises `u` by exactly 1. -/
private lemma step {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
    (hj : j ≠ depot p) : v.x i j = 0 ∨ v.u j = v.u i + 1 := by
  rcases h.hx_bin i j with a | a
  · exact Or.inl a
  · right
    have := gap_zero h i j
    unfold gap at this
    rw [if_neg hj, a] at this
    omega

private lemma ne_depot_of_lt {p : Params} {i j : Fin p.n} (hij : i < j) : j ≠ depot p := by
  intro e
  have h0 : j.val = 0 := by rw [e]; rfl
  have hlt : i.val < j.val := hij
  omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h hn3
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hj := ne_depot_of_lt hij
    have := h.hx_bin i j
    have := h.hx_bin j i
    by_cases hi : i = depot p
    · subst hi
      have := after_depot h j hj
      have := before_depot h j hj
      have := p.hn
      omega
    · have := step h i j hj
      have := step h j i hi
      omega
  · intro i j hi hj hij
    have := step h i j hj
    have := step h j i hi
    have := h.hu_lo i hi
    have := h.hu_lo j hj
    have := h.hu_hi i hi
    have := h.hu_hi j hj
    have := p.hn
    rcases h.hx_bin i j with a | a <;> rcases h.hx_bin j i with b | b <;> rw [a, b] <;>
      omega

end EvoCut.Tsp.CutProof
