/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_kamiche_20261116_215959_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_kamiche_20261116_215959_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut combines the best elements of both parents by implementing a targeted strengthening approach that focuses on the most effective constraint types while avoiding redundancy. It retains the essential two-cycle elimination constraints from both parents but refines the strengthening by using only the most impactful lifted constraints that involve the depot. The new cut avoids creating excessiv...
families:   2-cycle elimination; subtour on 3 nodes; subtour on node sets
labels:     2-cycle elimination (subtour of length 2); depot 2-cycle strengthening; depot-anchored 3-cycle (triangle) elimination; subtour elimination on node sets
techniques: a closed sub-cycle on a node set S avoiding the depot has all in/out flow inside S, so row and column sums over S equal 1; MTZ constraints summed over arcs inside S give sum x_km(u_k - u_m + 1) <= 0, but the sum telescopes to |S| > 0, a contradiction; if x_ab = 1 then every other arc into b and every other arc out of a is zero (degree-1 in/out equalities with binary x); sum of binaries equal to 1 with one term already 1 forces the others to 0; two opposite arcs between non-depot nodes give u_i - u_j + 1 <= 0 and u_j - u_i + 1 <= 0, contradicting each other; depot 2-cycle or depot triangle leaves the remaining nodes as a depot-free closed subtour, which no_closed rules out; a third distinct node exists since n is large enough (cardinality argument); proof by contradiction: if the sum exceeds the bound, binarity forces all arcs to equal 1
summary:    The cut forbids 2-cycles between any pair of nodes (including with the depot) and forbids depot-i-j-depot triangles, i.e. x_ij + x_ji <= 1 and x_0i + x_ij + x_j0 <= 2. For non-depot pairs the two MTZ inequalities contradict each other; for depot cycles, binarity and degree-1 constraints isolate the remaining nodes into a closed depot-free subtour, which summing MTZ over its arcs shows is impossible.
lines:      158 (proof part 144)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_kamiche_20261116_215959_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma no_closed (p : Params) (v : Vars p) (h : Feasible p v) (S : Finset (Fin p.n))
  lemma col_zero (p : Params) (v : Vars p) (h : Feasible p v) (a b c : Fin p.n)
  lemma row_zero (p : Params) (v : Vars p) (h : Feasible p v) (a b c : Fin p.n)
  lemma exists_other (p : Params) (a b c : Fin p.n) : ∃ k, k ≠ a ∧ k ≠ b ∧ k ≠ c
  lemma two_depot (p : Params) (v : Vars p) (h : Feasible p v) (i : Fin p.n)
  lemma tri (p : Params) (v : Vars p) (h : Feasible p v) (i j : Fin p.n)
  lemma two_cycle (p : Params) (v : Vars p) (h : Feasible p v) (i j : Fin p.n)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Two-cycle, depot-strengthening and selective lifted constraints, as added by the Python code. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ i : Fin p.n, i ≠ depot p → v.x (depot p) i + v.x i (depot p) ≤ 1) ∧
  (∀ i j : Fin p.n, i ≠ depot p → i < j → j ≠ depot p →
    v.x (depot p) i + v.x i j + v.x j (depot p) ≤ 2)

private lemma no_closed (p : Params) (v : Vars p) (h : Feasible p v) (S : Finset (Fin p.n))
    (hne : S.Nonempty) (hd : depot p ∉ S)
    (hrow : ∀ k ∈ S, ∀ m, m ∉ S → v.x k m = 0)
    (hcol : ∀ m ∈ S, ∀ k, k ∉ S → v.x k m = 0) : False := by
  have hr : ∀ k ∈ S, ∑ m ∈ S, v.x k m = 1 := by
    intro k hk
    rw [← h.hout k]
    exact Finset.sum_subset (Finset.subset_univ S) (fun m _ hm => hrow k hk m hm)
  have hc : ∀ m ∈ S, ∑ k ∈ S, v.x k m = 1 := by
    intro m hm
    rw [← h.hin m]
    exact Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => hcol m hm k hk)
  have hterm : ∀ k ∈ S, ∀ m ∈ S, v.x k m * (v.u k - v.u m) + v.x k m ≤ 0 := by
    intro k hk m hm
    by_cases hkm : k = m
    · subst hkm; rw [h.hx_self]; simp
    · have := h.hmtz k m (fun e => hd (e ▸ hk)) (fun e => hd (e ▸ hm)) hkm
      rcases h.hx_bin k m with e | e
      · rw [e]; simp
      · rw [e] at this ⊢; linarith
  have hsum : ∑ k ∈ S, ∑ m ∈ S, (v.x k m * (v.u k - v.u m) + v.x k m) ≤ 0 :=
    Finset.sum_nonpos (fun k hk => Finset.sum_nonpos (fun m hm => hterm k hk m hm))
  have hexp : ∑ k ∈ S, ∑ m ∈ S, (v.x k m * (v.u k - v.u m) + v.x k m) = (S.card : ℤ) := by
    simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ k ∈ S, ∑ m ∈ S, v.x k m * v.u k = ∑ k ∈ S, v.u k := by
      apply Finset.sum_congr rfl; intro k hk
      rw [← Finset.sum_mul, hr k hk, one_mul]
    have h2 : ∑ k ∈ S, ∑ m ∈ S, v.x k m * v.u m = ∑ m ∈ S, v.u m := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m hm
      rw [← Finset.sum_mul, hc m hm, one_mul]
    have h3 : ∑ k ∈ S, ∑ m ∈ S, v.x k m = (S.card : ℤ) := by
      rw [Finset.sum_congr rfl hr]; simp
    rw [h1, h2, h3]; ring
  have := hne.card_pos
  omega

private lemma col_zero (p : Params) (v : Vars p) (h : Feasible p v) (a b c : Fin p.n)
    (hab : v.x a b = 1) (hc : c ≠ a) : v.x c b = 0 := by
  have h1 : ∑ i ∈ ({a, c} : Finset (Fin p.n)), v.x i b ≤ ∑ i, v.x i b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => by rcases h.hx_bin i b with e | e <;> omega)
  rw [Finset.sum_pair (Ne.symm hc), h.hin b] at h1
  rcases h.hx_bin c b with e | e <;> omega

private lemma row_zero (p : Params) (v : Vars p) (h : Feasible p v) (a b c : Fin p.n)
    (hab : v.x a b = 1) (hc : c ≠ b) : v.x a c = 0 := by
  have h1 : ∑ j ∈ ({b, c} : Finset (Fin p.n)), v.x a j ≤ ∑ j, v.x a j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => by rcases h.hx_bin a i with e | e <;> omega)
  rw [Finset.sum_pair (Ne.symm hc), h.hout a] at h1
  rcases h.hx_bin a c with e | e <;> omega

private lemma exists_other (p : Params) (a b c : Fin p.n) : ∃ k, k ≠ a ∧ k ≠ b ∧ k ≠ c := by
  by_contra hcon
  push_neg at hcon
  have hsub : (Finset.univ : Finset (Fin p.n)) ⊆ {a, b, c} := by
    intro k _
    by_cases h1 : k = a
    · simp [h1]
    by_cases h2 : k = b
    · simp [h2]
    have := hcon k h1 h2
    simp [this]
  have h3 := Finset.card_le_card hsub
  have h4 : ({a, b, c} : Finset (Fin p.n)).card ≤ 3 := Finset.card_le_three
  simp only [Finset.card_univ, Fintype.card_fin] at h3
  have := p.hn
  omega

private lemma two_depot (p : Params) (v : Vars p) (h : Feasible p v) (i : Fin p.n)
    (hi : i ≠ depot p) : v.x (depot p) i + v.x i (depot p) ≤ 1 := by
  by_contra hcon
  have e1 : v.x (depot p) i = 1 := by
    rcases h.hx_bin (depot p) i with e | e <;> rcases h.hx_bin i (depot p) with f | f <;> omega
  have e2 : v.x i (depot p) = 1 := by
    rcases h.hx_bin (depot p) i with e | e <;> rcases h.hx_bin i (depot p) with f | f <;> omega
  obtain ⟨k, hk1, hk2, _⟩ := exists_other p (depot p) i i
  refine no_closed p v h (Finset.univ.filter (fun k => k ≠ depot p ∧ k ≠ i)) ⟨k, by simp [hk1, hk2]⟩
    (by simp) ?_ ?_
  · intro k hk m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hk hm
    rcases hm with hm | hm
    · subst hm; exact col_zero p v h i _ k e2 hk.2
    · subst hm; exact col_zero p v h _ m k e1 hk.1
  · intro m hm k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hm hk
    rcases hk with hk | hk
    · subst hk; exact row_zero p v h _ i m e1 hm.2
    · subst hk; exact row_zero p v h _ _ m e2 hm.1

private lemma tri (p : Params) (v : Vars p) (h : Feasible p v) (i j : Fin p.n)
    (hi : i ≠ depot p) (hij : i < j) (hj : j ≠ depot p) :
    v.x (depot p) i + v.x i j + v.x j (depot p) ≤ 2 := by
  by_contra hcon
  have b1 := h.hx_bin (depot p) i
  have b2 := h.hx_bin i j
  have b3 := h.hx_bin j (depot p)
  have e1 : v.x (depot p) i = 1 := by omega
  have e2 : v.x i j = 1 := by omega
  have e3 : v.x j (depot p) = 1 := by omega
  have hne : i ≠ j := ne_of_lt hij
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_other p (depot p) i j
  refine no_closed p v h (Finset.univ.filter (fun k => k ≠ depot p ∧ k ≠ i ∧ k ≠ j))
    ⟨k, by simp [hk1, hk2, hk3]⟩ (by simp) ?_ ?_
  · intro k hk m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hk hm
    rcases hm with hm | hm | hm
    · subst hm; exact col_zero p v h j _ k e3 hk.2.2
    · subst hm; exact col_zero p v h _ m k e1 hk.1
    · subst hm; exact col_zero p v h i m k e2 hk.2.1
  · intro m hm k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hm hk
    rcases hk with hk | hk | hk
    · subst hk; exact row_zero p v h _ i m e1 hm.2.1
    · subst hk; exact row_zero p v h _ j m e2 hm.2.2
    · subst hk; exact row_zero p v h _ _ m e3 hm.1

private lemma two_cycle (p : Params) (v : Vars p) (h : Feasible p v) (i j : Fin p.n)
    (hij : i < j) : v.x i j + v.x j i ≤ 1 := by
  by_cases hi : i = depot p
  · subst hi
    exact two_depot p v h j (ne_of_gt hij)
  by_cases hj : j = depot p
  · subst hj
    have := two_depot p v h i hi
    omega
  by_contra hcon
  have e1 : v.x i j = 1 := by
    rcases h.hx_bin i j with e | e <;> rcases h.hx_bin j i with f | f <;> omega
  have e2 : v.x j i = 1 := by
    rcases h.hx_bin i j with e | e <;> rcases h.hx_bin j i with f | f <;> omega
  have m1 := h.hmtz i j hi hj (ne_of_lt hij)
  have m2 := h.hmtz j i hj hi (ne_of_gt hij)
  rw [e1] at m1
  rw [e2] at m2
  linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  exact ⟨fun i j hij => two_cycle p v h i j hij,
    fun i hi => two_depot p v h i hi,
    fun i j hi hij hj => tri p v h i j hi hij hj⟩

end EvoCut.Tsp.CutProof
