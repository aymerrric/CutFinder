/- LIBRARY LABELS
name:       tsp_sonnet-sample_albatros_20261122_175851_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_sonnet-sample_albatros_20261122_175851_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut combines two families that were not in the rejected answer. The first tightens the position variables u[j] using the depot arcs. In any tour u[j]=2 if x[1,j]=1, u[j]=n if x[j,1]=1, and 3≤u[j]≤n-1 otherwise (for n≥3 the two depot arcs cannot both be 1). So 3 - x[1,j] + (n-3)·x[j,1] ≤ u[j] ≤ n-1 + x[j,1] - (n-3)·x[1,j] holds exactly in every case. This only needs 2(n-1) rows and strengthens...
families:   depot position bounds; 2-cycle elimination
labels:     lifted MTZ bounds on depot arcs; depot-arc bounds on position variables u; 2-cycle elimination (x_ij + x_ji <= 1)
techniques: MTZ slack gap(i,j) is nonnegative for every arc, with arcs into the depot shifted by n; sum of all gaps equals 0 by in/out degree equations, so every gap is 0 (tight MTZ on used arcs); sum of nonnegative terms equal to zero forces each term to be zero; sum of binaries equal to 1 has one nonzero term (predecessor or successor exists); city right after the depot has u = 2, city right before the depot has u = n; an arc into a non-depot city raises u by exactly 1; a city not right after the depot has u >= 3, and one not right before the depot has u <= n-1; case split on binary values of x(depot,j) and x(j,depot) closed by omega
summary:    The cut gives lifted bounds 3 - x(depot,j) + (n-3) x(j,depot) <= u_j <= n-1 + x(j,depot) - (n-3) x(depot,j) for non-depot cities, plus x_ij + x_ji <= 1 for i<j, valid when n >= 4. The proof shows the MTZ slack summed over all arcs (with an n shift on depot-entering arcs) is zero while each term is nonnegative, so MTZ is tight on every used arc; this yields u=2 after the depot, u=n before it, and u increments by 1 along arcs, after which the bounds and the 2-cycle exclusion follow by case analysis on the binaries with omega.
lines:      178 (proof part 162)
prover:     sonnet agent   source: tsp_sonnet-sample_albatros_20261122_175851_sonnet_agent   added: 2026-12-06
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
  lemma low {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma up {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma ne_depot_of_lt {p : Params} {i j : Fin p.n} (hij : i < j) : j ≠ depot p
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The added cuts: depot-arc bounds on `u` (both sides) and 2-cycle elimination, all under `n ≥ 4`. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (4 ≤ p.n →
    (∀ j : Fin p.n, j ≠ depot p →
      3 - v.x (depot p) j + ((p.n : ℤ) - 3) * v.x j (depot p) ≤ v.u j) ∧
    (∀ j : Fin p.n, j ≠ depot p →
      v.u j ≤ (p.n : ℤ) - 1 + v.x j (depot p) - ((p.n : ℤ) - 3) * v.x (depot p) j) ∧
    (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1))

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
  intro p v h hn4
  have hdu := h.hu_depot
  refine ⟨?_, ?_, ?_⟩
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

end EvoCut.Tsp.CutProof
