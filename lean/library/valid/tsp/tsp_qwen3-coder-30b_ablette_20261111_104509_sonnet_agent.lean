/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_ablette_20261111_104509_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_ablette_20261111_104509_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut combines the adaptive thresholding of both parents with a more sophisticated selection mechanism for triangle constraints. It uses the geometric mean as the primary threshold but applies a hybrid approach that balances between parent 1's conservative factor (0.5) and parent 2's aggressive factor (0.55). The constraint selection is guided by a hybrid metric that identifies promising triang...
families:   2-cycle elimination; subtour on 3 nodes
labels:     2-cycle elimination (subtour elimination on 2-node sets); 3-cycle elimination (subtour elimination on 3-node sets); triangle inequality-style cut on arcs x_ij + x_jk + x_ki <= 2; lifted 3-node subtour cut x_ij + x_jk + x_ki + x_ik <= 3; cost-threshold conditioned cuts (arc cost <= 0.525 times geometric mean)
techniques: a tour leaves each city exactly once, so an outgoing arc exists from any city (sum of binaries equal to 1 has one nonzero term); a tour enters each city exactly once, so if x_ab = 1 then x_a'b = 0 for a' != a; MTZ positions strictly increase along each used arc between non-depot cities; contradiction from summing MTZ inequalities around a 2-cycle or 3-cycle not through the depot; if the cycle touches the depot, pick an outside city l with maximal u among cities not on the cycle (n >= 4 gives one exists); the successor m of l cannot lie on the cycle because in-degree is already used up, so MTZ gives u_m > u_l, contradicting maximality; binary variables with sum >= 3 on three arcs force all three to equal 1 (omega case analysis); the 4-arc lifted cut follows from the 3-arc cut plus x_ik <= 1
summary:    The cut forbids 2-cycles x_ij + x_ji <= 1 and triangles x_ij + x_jk + x_ki <= 2 (plus the lifted version with x_ik <= 3) whenever some arc cost is below 0.525 times the geometric mean cost. The proof shows by contradiction that no feasible point can use all arcs of a 2- or 3-cycle: if the cycle avoids the depot the MTZ constraints sum to a contradiction, otherwise it takes an outside city with maximal u, follows its outgoing arc using in-degree 1 to rule out landing on the cycle, and derives a contradiction from MTZ.
lines:      150 (proof part 127)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_ablette_20261111_104509_sonnet_agent   added: 2026-12-05
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma in_zero {p : Params} {v : Vars p} (h : Feasible p v) {a a' b : Fin p.n}
  lemma out_exists {p : Params} {v : Vars p} (h : Feasible p v) (l : Fin p.n)
  lemma exists_outside {p : Params} (S : Finset (Fin p.n)) (hS : S.card ≤ 3)
  lemma no_two {p : Params} {v : Vars p} (h : Feasible p v) {i j : Fin p.n}
  lemma no_triangle {p : Params} {v : Vars p} (h : Feasible p v) {i j k : Fin p.n}
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Geometric mean of the arc costs c[i,j] over all ordered pairs i ≠ j. -/
noncomputable def geomMean (p : Params) : ℝ :=
  Real.exp ((∑ i : Fin p.n, ∑ j : Fin p.n, if i ≠ j then Real.log (p.c i j) else 0)
    / ((p.n * (p.n - 1) : ℕ) : ℝ))

/-- The threshold 0.525 times the geometric mean. -/
noncomputable def threshold (p : Params) : ℝ := geomMean p * (0.525 : ℝ)

/-- The cut: 2-cycle constraints and the two triangle families, with the Python loop conditions. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → p.c i j ≤ threshold p → v.x i j + v.x j i ≤ 1) ∧
  (∀ i j k : Fin p.n, i < j → j < k →
    (p.c i j ≤ threshold p ∨ p.c j k ≤ threshold p ∨ p.c k i ≤ threshold p) →
    (v.x i j + v.x j k + v.x k i ≤ 2 ∧
     v.x i j + v.x j k + v.x k i + v.x i k ≤ 3))

private lemma in_zero {p : Params} {v : Vars p} (h : Feasible p v) {a a' b : Fin p.n}
    (hne : a ≠ a') (h1 : v.x a b = 1) : v.x a' b = 0 := by
  have hs := h.hin b
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => v.x i b)
    (Finset.subset_univ ({a, a'} : Finset (Fin p.n)))
    (fun i _ _ => by show 0 ≤ v.x i b; rcases h.hx_bin i b with h0 | h0 <;> omega)
  rw [Finset.sum_pair hne] at hle
  simp only at hle
  rcases h.hx_bin a' b with h0 | h0 <;> omega

private lemma out_exists {p : Params} {v : Vars p} (h : Feasible p v) (l : Fin p.n) :
    ∃ m, v.x l m = 1 := by
  by_contra hc
  push_neg at hc
  have h0 : ∑ j, v.x l j = 0 := Finset.sum_eq_zero (fun j _ => by
    rcases h.hx_bin l j with h0 | h0
    · exact h0
    · exact absurd h0 (hc j))
  have := h.hout l
  omega

/-- A point outside a set of at most three cities (n ≥ 4) with maximal u. -/
private lemma exists_outside {p : Params} (S : Finset (Fin p.n)) (hS : S.card ≤ 3) :
    ∃ l, l ∉ S := by
  by_contra hno
  push_neg at hno
  have hsub : (Finset.univ : Finset (Fin p.n)) ⊆ S := fun l _ => hno l
  have := Finset.card_le_card hsub
  simp only [Finset.card_univ, Fintype.card_fin] at this
  have := p.hn
  omega

private lemma no_two {p : Params} {v : Vars p} (h : Feasible p v) {i j : Fin p.n}
    (hij : i ≠ j) (h1 : v.x i j = 1) (h2 : v.x j i = 1) : False := by
  by_cases hd : i ≠ depot p ∧ j ≠ depot p
  · obtain ⟨di, dj⟩ := hd
    have a1 := h.hmtz i j di dj hij
    have a2 := h.hmtz j i dj di hij.symm
    rw [h1] at a1; rw [h2] at a2
    omega
  · have hS : (Finset.univ.filter (fun l : Fin p.n => l ≠ i ∧ l ≠ j)).Nonempty := by
      obtain ⟨l, hl⟩ := exists_outside (p := p) {i, j} (Finset.card_le_two.trans (by norm_num))
      refine ⟨l, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [hl.1, hl.2]
    obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image _ (fun l => v.u l) hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl hmax
    obtain ⟨li, lj⟩ := hl
    have ld : l ≠ depot p := by
      intro e
      apply hd
      constructor <;> intro e2 <;> simp_all
    obtain ⟨m, hm⟩ := out_exists h l
    have mj : m ≠ j := by intro e; rw [e] at hm; have := in_zero h li.symm h1; omega
    have mi : m ≠ i := by intro e; rw [e] at hm; have := in_zero h lj.symm h2; omega
    have ml : l ≠ m := by intro e; subst e; have := h.hx_self l; omega
    have md : m ≠ depot p := by
      intro e
      apply hd
      constructor <;> intro e2 <;> simp_all
    have a := h.hmtz l m ld md ml
    rw [hm] at a
    have := hmax m ⟨mi, mj⟩
    omega

private lemma no_triangle {p : Params} {v : Vars p} (h : Feasible p v) {i j k : Fin p.n}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (h1 : v.x i j = 1) (h2 : v.x j k = 1) (h3 : v.x k i = 1) : False := by
  by_cases hd : i ≠ depot p ∧ j ≠ depot p ∧ k ≠ depot p
  · obtain ⟨di, dj, dk⟩ := hd
    have a1 := h.hmtz i j di dj hij
    have a2 := h.hmtz j k dj dk hjk
    have a3 := h.hmtz k i dk di hki
    rw [h1] at a1; rw [h2] at a2; rw [h3] at a3
    omega
  · have hS : (Finset.univ.filter (fun l : Fin p.n => l ≠ i ∧ l ≠ j ∧ l ≠ k)).Nonempty := by
      obtain ⟨l, hl⟩ := exists_outside (p := p) {i, j, k} (Finset.card_le_three)
      refine ⟨l, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [hl.1, hl.2.1, hl.2.2]
    obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image _ (fun l => v.u l) hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl hmax
    obtain ⟨li, lj, lk⟩ := hl
    have ld : l ≠ depot p := by
      intro e
      apply hd
      refine ⟨?_, ?_, ?_⟩ <;> intro e2 <;> simp_all
    obtain ⟨m, hm⟩ := out_exists h l
    have mj : m ≠ j := by intro e; rw [e] at hm; have := in_zero h li.symm h1; omega
    have mk : m ≠ k := by intro e; rw [e] at hm; have := in_zero h lj.symm h2; omega
    have mi : m ≠ i := by intro e; rw [e] at hm; have := in_zero h lk.symm h3; omega
    have ml : l ≠ m := by intro e; subst e; have := h.hx_self l; omega
    have md : m ≠ depot p := by
      intro e
      apply hd
      refine ⟨?_, ?_, ?_⟩ <;> intro e2 <;> simp_all
    have a := h.hmtz l m ld md ml
    rw [hm] at a
    have := hmax m ⟨mi, mj, mk⟩
    omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hf : Feasible p v := h
  have key : ∀ i j k : Fin p.n, i < j → j < k → v.x i j + v.x j k + v.x k i ≤ 2 := by
    intro i j k hij hjk
    have hne1 : i ≠ j := ne_of_lt hij
    have hne2 : j ≠ k := ne_of_lt hjk
    have hne3 : k ≠ i := (lt_trans hij hjk).ne'
    by_contra hc
    have b1 := hf.hx_bin i j
    have b2 := hf.hx_bin j k
    have b3 := hf.hx_bin k i
    exact no_triangle hf hne1 hne2 hne3 (by omega) (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · intro i j hij _
    have hne : i ≠ j := ne_of_lt hij
    have b1 := hf.hx_bin i j
    have b2 := hf.hx_bin j i
    by_contra hcon
    exact no_two hf hne (by omega) (by omega)
  · intro i j k hij hjk _
    have k1 := key i j k hij hjk
    have k2 := hf.hx_bin i k
    exact ⟨k1, by omega⟩

end EvoCut.Tsp.CutProof
