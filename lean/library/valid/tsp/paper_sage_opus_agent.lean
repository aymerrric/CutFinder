/- LIBRARY LABELS
name:       paper_sage_opus_agent
claim:      valid
problem:    tsp
python:     paper_sage_opus_agent.py   (the cut's Python code and idea, next to this file)
idea:       (see the comments of the code)
families:   2-cycle elimination; subtour on 3 nodes; lifted MTZ; depot position bounds
labels:     2-cycle elimination; depot 3-cycle elimination (subtour elimination on node sets of size 3 containing the depot); lifted MTZ constraints (Desrochers-Laporte); MTZ position lower bounds anchored at the depot; MTZ position upper bounds anchored at the depot
techniques: define a nonnegative gap per arc: x_ij*(u_j - u_i - 1) plus n*x_ij for arcs entering the depot; each gap is nonnegative by MTZ and the bounds on u; the gaps sum to zero because the sums of x_ij*u_j and x_ij*u_i both equal the sum of u, there are n arcs, and one arc enters the depot; a sum of nonnegative terms equal to 0 forces every term to 0, so every arc satisfies its tight MTZ equality; the successor of the depot has u = 2 and the predecessor of the depot has u = n; any arc into a non-depot city raises u by exactly 1; a city not right after the depot has u >= 3 and a city not right before it has u <= n-1, since its predecessor or successor is a non-depot city; two distinct entries of a nonnegative family sum to at most the total, which gives the depot out-degree and in-degree bounds
summary:    The cut combines 2-cycle elimination, a depot 3-cycle bound, lifted MTZ inequalities and depot-anchored lower and upper bounds on the positions u. The proof shows that every arc's MTZ slack is exactly zero by a sum-of-nonnegative-gaps argument, so u increases by 1 along each arc, equals 2 right after the depot and n right before it, and each cut family then follows by case analysis on the binary values.
lines:      232 (proof part 211)
prover:     opus agent   source: paper_sage_opus_agent   added: 2026-11-30
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma pair_le {n : ℕ} {f : Fin n → ℤ} (hnn : ∀ k, 0 ≤ f k) {a b : Fin n}
  lemma exists_one_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
  def gap (p : Params) (v : Vars p) (i j : Fin p.n) : ℤ
  lemma gap_nonneg {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma gap_sum {p : Params} {v : Vars p} (h : Feasible p v)
  lemma gap_zero {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma after_depot {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma before_depot {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma step {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma low {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma up {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma ne_depot_of_lt {p : Params} {i j : Fin p.n} (hij : i < j) : j ≠ depot p
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- SAGE-TSP cut: no 2-cycle, no depot 3-cycle, lifted MTZ, and position bounds anchored at the depot (city 1 = `depot p`). -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ i j : Fin p.n, depot p < i → i < j →
    v.x (depot p) i + v.x i (depot p) + v.x (depot p) j + v.x j (depot p)
      + v.x i j + v.x j i ≤ 2) ∧
  (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i ≠ j →
    v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j + ((p.n : ℤ) - 3) * v.x j i
      ≤ (p.n : ℤ) - 2) ∧
  (∀ i : Fin p.n, i ≠ depot p →
    3 - v.x (depot p) i + ((p.n : ℤ) - 3) * v.x i (depot p) ≤ v.u i) ∧
  (∀ i : Fin p.n, i ≠ depot p →
    v.u i ≤ ((p.n : ℤ) - 1) + v.x i (depot p) - ((p.n : ℤ) - 3) * v.x (depot p) i)

/-!
Proof. For every arc `(i, j)` put `gap i j = x i j * (u j - u i - 1) + [j = depot] * n * x i j`.
Each gap is `≥ 0` (MTZ, bounds on `u`), and their sum is `0` (the terms `x i j * u j` and
`x i j * u i` both sum to `∑ u`, the arcs number `n`, one of them enters the depot). So every
gap is `0`: the successor of the depot has `u = 2`, its predecessor `u = n`, and every other arc
raises `u` by exactly 1. Hence `u = 2` only right after the depot and `u = n` only right before
it, and each family of the cut follows by case analysis on the 0/1 values (`n ≥ 4`).
-/

/-- In a nonnegative family, two distinct entries sum to at most the total. -/
private lemma pair_le {n : ℕ} {f : Fin n → ℤ} (hnn : ∀ k, 0 ≤ f k) {a b : Fin n}
    (hab : a ≠ b) : f a + f b ≤ ∑ k, f k := by
  have hle : ∑ k ∈ ({a, b} : Finset (Fin n)), f k ≤ ∑ k, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hnn k)
  rwa [Finset.sum_pair hab] at hle

/-- In a 0/1 family that sums to 1, some entry is 1. -/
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

/-- A city not right after the depot has `u ≥ 3`. -/
private lemma low {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
    (hi : i ≠ depot p) : v.x (depot p) i = 1 ∨ 3 ≤ v.u i := by
  obtain ⟨k, hk⟩ := exists_one_of_sum_one (f := fun a => v.x a i) (fun a => h.hx_bin a i)
    (h.hin i)
  by_cases hkd : k = depot p
  · subst hkd
    exact Or.inl hk
  · right
    have := step h k i hi
    have := h.hu_lo k hkd
    omega

/-- A city not right before the depot has `u ≤ n - 1`. -/
private lemma up {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
    (_hi : i ≠ depot p) : v.x i (depot p) = 1 ∨ v.u i ≤ (p.n : ℤ) - 1 := by
  obtain ⟨l, hl⟩ := exists_one_of_sum_one (h.hx_bin i) (h.hout i)
  by_cases hld : l = depot p
  · subst hld
    exact Or.inl hl
  · right
    have := step h i l hld
    have := h.hu_hi l hld
    omega

private lemma ne_depot_of_lt {p : Params} {i j : Fin p.n} (hij : i < j) : j ≠ depot p := by
  intro e
  have h0 : j.val = 0 := by rw [e]; rfl
  have hlt : i.val < j.val := hij
  omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hn := p.hn
  have hdu := h.hu_depot
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hj := ne_depot_of_lt hij
    have := h.hx_bin i j
    have := h.hx_bin j i
    by_cases hi : i = depot p
    · subst hi
      have := after_depot h j hj
      have := before_depot h j hj
      omega
    · have := step h i j hj
      have := step h j i hi
      omega
  · intro i j hi hij
    have hi' : i ≠ depot p := ne_depot_of_lt hi
    have hj : j ≠ depot p := ne_depot_of_lt (lt_trans hi hij)
    have hne : i ≠ j := ne_of_lt hij
    have hnn1 : ∀ k, 0 ≤ v.x (depot p) k := fun k => by
      rcases h.hx_bin (depot p) k with a | a <;> omega
    have hnn2 : ∀ k, 0 ≤ (fun a => v.x a (depot p)) k := fun k => by
      rcases h.hx_bin k (depot p) with a | a <;> simp [a]
    have ho := pair_le hnn1 hne
    have hI := pair_le hnn2 hne
    rw [h.hout] at ho
    rw [h.hin] at hI
    have := h.hx_bin (depot p) i
    have := h.hx_bin i (depot p)
    have := h.hx_bin (depot p) j
    have := h.hx_bin j (depot p)
    have := h.hx_bin i j
    have := h.hx_bin j i
    have := after_depot h i hi'
    have := before_depot h i hi'
    have := after_depot h j hj
    have := before_depot h j hj
    have := step h i j hj
    have := step h j i hi'
    omega
  · intro i j hi hj hij
    have := step h i j hj
    have := step h j i hi
    have := h.hu_lo i hi
    have := h.hu_lo j hj
    have := h.hu_hi i hi
    have := h.hu_hi j hj
    rcases h.hx_bin i j with a | a <;> rcases h.hx_bin j i with b | b <;> rw [a, b] <;>
      omega
  · intro i hi
    have := after_depot h i hi
    have := before_depot h i hi
    have := low h i hi
    have := h.hu_lo i hi
    rcases h.hx_bin (depot p) i with a | a <;> rcases h.hx_bin i (depot p) with b | b <;>
      rw [a, b] <;> omega
  · intro i hi
    have := after_depot h i hi
    have := before_depot h i hi
    have := up h i hi
    have := h.hu_hi i hi
    rcases h.hx_bin (depot p) i with a | a <;> rcases h.hx_bin i (depot p) with b | b <;>
      rw [a, b] <;> omega
