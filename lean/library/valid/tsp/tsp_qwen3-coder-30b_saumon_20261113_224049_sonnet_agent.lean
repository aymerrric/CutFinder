/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_saumon_20261113_224049_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_saumon_20261113_224049_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut combines the strengths of both parents by using a hybrid approach that leverages the two-cycle elimination from both parents while introducing a novel constraint structure. It maintains the valid triangle inequality constraints but uses a completely different pattern: instead of checking divisibility conditions on city index sums, it enforces that in any valid tour, if three cities form a...
families:   2-cycle elimination; subtour on 3 nodes
labels:     2-cycle elimination; 3-cycle (triangle) subtour elimination on ordered node triples; subtour elimination on small node sets (cycles of length 2 and 3); MTZ-based cycle exclusion
techniques: binary variables summing above the bound must all equal 1; in-degree and out-degree equal 1 so a node with a chosen arc has all other arcs into/out of it equal 0; a closed cycle avoiding the depot contradicts MTZ because u strictly increases along each arc; summing MTZ inequalities x_ij (u_i - u_j) ≤ -x_ij around the cycle gives 0 ≤ -card; a cycle through the depot is closed, so the remaining nodes form a depot-free sub-circuit with in/out degree 1; case split on whether the smallest node is the depot; double-sum interchange showing the sum of x_ij(u_i - u_j) over a set with unit degrees is 0; a set T closed under the arcs with card < n leaves a nonempty complement that forms a depot-free cycle
summary:    The cut says that arcs i→j and j→i cannot both be used, and that the directed triangle a→b→c→a cannot be fully used, for the selected index triples. The proof assumes the binary arcs all equal 1 and then either derives a contradiction from the MTZ inequalities when the cycle avoids the depot, or, when it contains the depot, shows the cycle is closed under the degree constraints so the complement forms a depot-free cycle that is excluded by summing MTZ inequalities.
lines:      175 (proof part 161)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_saumon_20261113_224049_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma uniq_in {p : Params} {v : Vars p} (hf : Feasible p v) {k i j : Fin p.n}
  lemma uniq_out {p : Params} {v : Vars p} (hf : Feasible p v) {k i j : Fin p.n}
  lemma no_cycle {p : Params} {v : Vars p} (hf : Feasible p v) (R : Finset (Fin p.n))
  lemma no_cycleT {p : Params} {v : Vars p} (hf : Feasible p v) (T : Finset (Fin p.n))
  lemma depot_eq {p : Params} (a : Fin p.n) (h : a.val = 0) : a = depot p
  lemma ne_depot {p : Params} (a : Fin p.n) (h : a.val ≠ 0) : a ≠ depot p
  lemma two_cycle {p : Params} {v : Vars p} (hf : Feasible p v) (a b : Fin p.n)
  lemma triangle {p : Params} {v : Vars p} (hf : Feasible p v) (a b c : Fin p.n)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The cut: two-cycle elimination `x[i,j] + x[j,i] ≤ 1` for `i < j`, plus the triangle constraints `x[i,j] + x[j,k] + x[k,i] ≤ 2` for `i<j<k`, `j ≤ i+7`, `k ≤ j+7`, `(i+j+k) % 7 = 0` (Python cities `i = a+1` etc.). -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ a b : Fin p.n, a < b → v.x a b + v.x b a ≤ 1) ∧
  (∀ a b c : Fin p.n, a < b → b < c → b.val ≤ a.val + 7 → c.val ≤ b.val + 7 →
    (a.val + 1 + (b.val + 1) + (c.val + 1)) % 7 = 0 →
    v.x a b + v.x b c + v.x c a ≤ 2)

private lemma uniq_in {p : Params} {v : Vars p} (hf : Feasible p v) {k i j : Fin p.n}
    (hk : v.x k j = 1) (hik : i ≠ k) : v.x i j = 0 := by
  have h1 := hf.hin j
  have hb := hf.hx_bin
  have hsub : ({k, i} : Finset (Fin p.n)) ⊆ Finset.univ := Finset.subset_univ _
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun t => v.x t j)
    (fun t _ _ => by show 0 ≤ v.x t j; rcases hb t j with h | h <;> omega)
  rw [Finset.sum_pair (Ne.symm hik)] at this
  beta_reduce at this
  rcases hb i j with h | h <;> omega

private lemma uniq_out {p : Params} {v : Vars p} (hf : Feasible p v) {k i j : Fin p.n}
    (hk : v.x j k = 1) (hik : i ≠ k) : v.x j i = 0 := by
  have h1 := hf.hout j
  have hb := hf.hx_bin
  have hsub : ({k, i} : Finset (Fin p.n)) ⊆ Finset.univ := Finset.subset_univ _
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun t => v.x j t)
    (fun t _ _ => by show 0 ≤ v.x j t; rcases hb j t with h | h <;> omega)
  rw [Finset.sum_pair (Ne.symm hik)] at this
  beta_reduce at this
  rcases hb j i with h | h <;> omega

private lemma no_cycle {p : Params} {v : Vars p} (hf : Feasible p v) (R : Finset (Fin p.n))
    (hd : depot p ∉ R) (hne : R.Nonempty)
    (hout : ∀ i ∈ R, ∑ j ∈ R, v.x i j = 1) (hin : ∀ j ∈ R, ∑ i ∈ R, v.x i j = 1) : False := by
  have h1 : ∑ i ∈ R, ∑ j ∈ R, v.x i j * (v.u i - v.u j) = 0 := by
    have e : ∀ i ∈ R, ∑ j ∈ R, v.x i j * (v.u i - v.u j)
        = v.u i * (∑ j ∈ R, v.x i j) - ∑ j ∈ R, v.x i j * v.u j := by
      intro i _
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib,
      Finset.sum_comm (f := fun i j => v.x i j * v.u j)]
    have : ∑ j ∈ R, ∑ i ∈ R, v.x i j * v.u j = ∑ j ∈ R, v.u j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.sum_mul, hin j hj, one_mul]
    rw [this]
    have : ∑ i ∈ R, v.u i * ∑ j ∈ R, v.x i j = ∑ i ∈ R, v.u i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hout i hi, mul_one]
    rw [this]; ring
  have h2 : ∀ i ∈ R, ∑ j ∈ R, v.x i j * (v.u i - v.u j) ≤ ∑ j ∈ R, (- v.x i j) := by
    intro i hi
    refine Finset.sum_le_sum fun j hj => ?_
    rcases hf.hx_bin i j with h | h
    · rw [h]; simp
    · have hij : i ≠ j := by
        rintro rfl; have := hf.hx_self i; omega
      have := hf.hmtz i j (fun e => hd (e ▸ hi)) (fun e => hd (e ▸ hj)) hij
      rw [h] at this ⊢; linarith
  have h3 := Finset.sum_le_sum h2
  rw [h1] at h3
  have h4 : ∑ i ∈ R, ∑ j ∈ R, (- v.x i j) = - (R.card : ℤ) := by
    rw [show ∑ i ∈ R, ∑ j ∈ R, (- v.x i j) = ∑ i ∈ R, (-1 : ℤ) from
      Finset.sum_congr rfl fun i hi => by rw [Finset.sum_neg_distrib, hout i hi]]
    simp
  have := hne.card_pos
  omega

private lemma no_cycleT {p : Params} {v : Vars p} (hf : Feasible p v) (T : Finset (Fin p.n))
    (hd : depot p ∈ T) (hcard : T.card < p.n)
    (hz : ∀ i, i ∉ T → ∀ j ∈ T, v.x i j = 0 ∧ v.x j i = 0) : False := by
  have hne : (Finset.univ.filter (fun i => i ∉ T)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have : T = Finset.univ := Finset.eq_univ_iff_forall.2 fun i => by
      by_contra hi; exact h (Finset.mem_univ i) hi
    rw [this, Finset.card_univ, Fintype.card_fin] at hcard; omega
  refine no_cycle hf _ (by simp [hd]) hne ?_ ?_
  · intro i hi
    have hi' : i ∉ T := by simpa using hi
    have := hf.hout i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∉ T)] at this
    have h0 : ∑ j ∈ Finset.univ.filter (fun j => ¬ (j ∉ T)), v.x i j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have : j ∈ T := by simpa using hj
        exact (hz i hi' j this).1
    omega
  · intro j hj
    have hj' : j ∉ T := by simpa using hj
    have := hf.hin j
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∉ T)] at this
    have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ (i ∉ T)), v.x i j = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have : i ∈ T := by simpa using hi
        exact (hz j hj' i this).2
    omega

private lemma depot_eq {p : Params} (a : Fin p.n) (h : a.val = 0) : a = depot p :=
  Fin.ext (by simp [depot, h])

private lemma ne_depot {p : Params} (a : Fin p.n) (h : a.val ≠ 0) : a ≠ depot p := by
  intro e; apply h; rw [e]; simp [depot]

private lemma two_cycle {p : Params} {v : Vars p} (hf : Feasible p v) (a b : Fin p.n)
    (hab : a < b) : v.x a b + v.x b a ≤ 1 := by
  by_contra hcon
  have h1 : v.x a b = 1 := by
    rcases hf.hx_bin a b with h | h <;> rcases hf.hx_bin b a with h' | h' <;> omega
  have h2 : v.x b a = 1 := by
    rcases hf.hx_bin a b with h | h <;> rcases hf.hx_bin b a with h' | h' <;> omega
  have hb : b ≠ depot p := ne_depot b (by have := Fin.lt_def.1 hab; omega)
  by_cases ha : a.val = 0
  · have had := depot_eq a ha
    subst had
    refine no_cycleT hf {depot p, b} (by simp) ?_ ?_
    · have := Finset.card_le_two (a := depot p) (b := b); have := p.hn; omega
    · intro i hi j hj
      simp at hi hj
      push_neg at hi
      rcases hj with rfl | rfl
      · exact ⟨uniq_in hf h2 hi.2, uniq_out hf h1 hi.2⟩
      · exact ⟨uniq_in hf h1 hi.1, uniq_out hf h2 hi.1⟩
  · have ha' := ne_depot a ha
    have m1 := hf.hmtz a b ha' hb (ne_of_lt hab)
    have m2 := hf.hmtz b a hb ha' (ne_of_gt hab)
    rw [h1] at m1; rw [h2] at m2; linarith

private lemma triangle {p : Params} {v : Vars p} (hf : Feasible p v) (a b c : Fin p.n)
    (hab : a < b) (hbc : b < c) : v.x a b + v.x b c + v.x c a ≤ 2 := by
  by_contra hcon
  have hbin := hf.hx_bin
  have h1 : v.x a b = 1 := by
    rcases hbin a b with h | h <;> rcases hbin b c with h' | h' <;>
      rcases hbin c a with h'' | h'' <;> omega
  have h2 : v.x b c = 1 := by
    rcases hbin a b with h | h <;> rcases hbin b c with h' | h' <;>
      rcases hbin c a with h'' | h'' <;> omega
  have h3 : v.x c a = 1 := by
    rcases hbin a b with h | h <;> rcases hbin b c with h' | h' <;>
      rcases hbin c a with h'' | h'' <;> omega
  have hlab := Fin.lt_def.1 hab
  have hlbc := Fin.lt_def.1 hbc
  have hb : b ≠ depot p := ne_depot b (by omega)
  have hc : c ≠ depot p := ne_depot c (by omega)
  by_cases ha : a.val = 0
  · have had := depot_eq a ha
    subst had
    refine no_cycleT hf {depot p, b, c} (by simp) ?_ ?_
    · have := Finset.card_le_three (a := depot p) (b := b) (c := c); have := p.hn; omega
    · intro i hi j hj
      simp at hi hj
      push_neg at hi
      rcases hj with rfl | rfl | rfl
      · exact ⟨uniq_in hf h3 hi.2.2, uniq_out hf h1 hi.2.1⟩
      · exact ⟨uniq_in hf h1 hi.1, uniq_out hf h2 hi.2.2⟩
      · exact ⟨uniq_in hf h2 hi.2.1, uniq_out hf h3 hi.1⟩
  · have ha' := ne_depot a ha
    have m1 := hf.hmtz a b ha' hb (ne_of_lt hab)
    have m2 := hf.hmtz b c hb hc (ne_of_lt hbc)
    have m3 := hf.hmtz c a hc ha' (ne_of_gt (lt_trans hab hbc))
    rw [h1] at m1; rw [h2] at m2; rw [h3] at m3; linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf
  exact ⟨fun a b hab => two_cycle hf a b hab,
    fun a b c hab hbc _ _ _ => triangle hf a b c hab hbc⟩

end EvoCut.Tsp.CutProof
