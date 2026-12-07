/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_harpie_20261116_215943_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_harpie_20261116_215943_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Degree constraint enforcement: This cut leverages the fundamental property that in any valid TSP tour, each city must have exactly degree 2 (one incoming and one outgoing arc). We can create a valid inequality by enforcing that for any subset of cities S, the number of arcs leaving S must be at least 2. However, we need to be more careful - since we're using the MTZ formulation, we know each city ...
families:   2-cycle elimination
labels:     2-cycle elimination; successor-flow continuation (no immediate return) constraint; path-continuation / forbidden reversal x[i,j] <= sum_{k not in {i,j}} x[j,k]
techniques: binary x equal to 0 makes the right-hand sum nonnegative; outgoing-degree equality gives every node exactly one successor; no self-loops, so the successor of j is not j; MTZ position strictly increases along an arc, so 2-cycles between non-depot nodes are impossible; 2-cycle through the depot ruled out by taking the node with max position among the remaining nodes; uniqueness of the incoming/outgoing arc (sum of binaries equal to 1 has one nonzero term); single term of a sum of nonnegative terms is at most the sum
summary:    For every ordered pair i ≠ j, if arc (i,j) is used then node j must continue to some node k other than i and j, so the sum of x[j,k] over k outside {i,j} is at least x[i,j]. The proof splits on x[i,j] being 0 (the sum is nonnegative) or 1 (take the unique successor k of j, show k ≠ j by no self-loops and k ≠ i by the 2-cycle exclusion via MTZ constraints, with a depot special case, then bound the sum below by that single term of value 1).
lines:      112 (proof part 100)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_harpie_20261116_215943_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma succ_ex {p : Params} {v : Vars p} (h : Feasible p v) (j : Fin p.n)
  lemma uniq_in {p : Params} {v : Vars p} (h : Feasible p v) (j a b : Fin p.n)
  lemma uniq_out {p : Params} {v : Vars p} (h : Feasible p v) (i a b : Fin p.n)
  lemma no_depot_2cycle {p : Params} {v : Vars p} (h : Feasible p v) (a : Fin p.n)
  lemma no_2cycle {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- For every ordered pair i ≠ j, the sum of x[j,k] over k ∉ {i, j} is at least x[i,j]. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ i j : Fin p.n, i ≠ j →
    (∑ k ∈ (Finset.univ.filter (fun k : Fin p.n => k ≠ i ∧ k ≠ j)), (v.x j k : ℝ)) ≥ (v.x i j : ℝ)

private lemma succ_ex {p : Params} {v : Vars p} (h : Feasible p v) (j : Fin p.n) :
    ∃ k, v.x j k = 1 := by
  by_contra hne
  push_neg at hne
  have h0 : ∑ k : Fin p.n, v.x j k = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rcases h.hx_bin j k with h1 | h1
    · exact h1
    · exact absurd h1 (hne k)
  have := h.hout j
  omega

private lemma uniq_in {p : Params} {v : Vars p} (h : Feasible p v) (j a b : Fin p.n)
    (hab : a ≠ b) (ha : v.x a j = 1) (hb : v.x b j = 1) : False := by
  have h1 : ∑ i ∈ ({a, b} : Finset (Fin p.n)), v.x i j ≤ ∑ i : Fin p.n, v.x i j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro i _ _
    rcases h.hx_bin i j with h1 | h1 <;> omega
  rw [Finset.sum_pair hab, ha, hb, h.hin j] at h1
  omega

private lemma uniq_out {p : Params} {v : Vars p} (h : Feasible p v) (i a b : Fin p.n)
    (hab : a ≠ b) (ha : v.x i a = 1) (hb : v.x i b = 1) : False := by
  have h1 : ∑ j ∈ ({a, b} : Finset (Fin p.n)), v.x i j ≤ ∑ j : Fin p.n, v.x i j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro j _ _
    rcases h.hx_bin i j with h1 | h1 <;> omega
  rw [Finset.sum_pair hab, ha, hb, h.hout i] at h1
  omega

private lemma no_depot_2cycle {p : Params} {v : Vars p} (h : Feasible p v) (a : Fin p.n)
    (ha : a ≠ depot p) (h1 : v.x (depot p) a = 1) (h2 : v.x a (depot p) = 1) : False := by
  set d := depot p with hd
  have hne : (Finset.univ.filter (fun r : Fin p.n => r ≠ d ∧ r ≠ a)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hsub : (Finset.univ : Finset (Fin p.n)) ⊆ {d, a} := by
      intro r _
      by_contra hr
      have : r ∈ Finset.univ.filter (fun r : Fin p.n => r ≠ d ∧ r ≠ a) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        exact hr
      rw [he] at this
      simp at this
    have := Finset.card_le_card hsub
    have h4 := p.hn
    have : ({d, a} : Finset (Fin p.n)).card ≤ 2 := Finset.card_le_two
    simp only [Finset.card_univ, Fintype.card_fin] at *
    omega
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image _ v.u hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hmax
  obtain ⟨s, hs⟩ := succ_ex h r
  have hrs : r ≠ s := by
    intro e; subst e; have := h.hx_self r; omega
  have hsd : s ≠ d := by
    intro e; rw [e] at hs
    exact uniq_in h d r a hr.2 hs h2
  have hsa : s ≠ a := by
    intro e; rw [e] at hs
    exact uniq_in h a r d hr.1 hs h1
  have := hmax s ⟨hsd, hsa⟩
  have := h.hmtz r s hr.1 hsd hrs
  rw [hs] at this
  omega

private lemma no_2cycle {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
    (hij : i ≠ j) (h1 : v.x i j = 1) (h2 : v.x j i = 1) : False := by
  by_cases hi : i = depot p
  · subst hi; exact no_depot_2cycle h j (Ne.symm hij) h1 h2
  by_cases hj : j = depot p
  · subst hj; exact no_depot_2cycle h i hi h2 h1
  have m1 := h.hmtz i j hi hj hij
  have m2 := h.hmtz j i hj hi (Ne.symm hij)
  rw [h1] at m1
  rw [h2] at m2
  omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h i j hij
  rcases h.hx_bin i j with h0 | h1
  · rw [h0]
    simp only [Int.cast_zero, ge_iff_le]
    apply Finset.sum_nonneg
    intro k _
    rcases h.hx_bin j k with h1 | h1 <;> simp [h1]
  · obtain ⟨k, hk⟩ := succ_ex h j
    have hkj : k ≠ j := by
      intro e; subst e; have := h.hx_self k; omega
    have hki : k ≠ i := by
      intro e; subst e; exact no_2cycle h k j hij h1 hk
    have hmem : k ∈ Finset.univ.filter (fun k : Fin p.n => k ≠ i ∧ k ≠ j) := by
      simp [hki, hkj]
    have := Finset.single_le_sum (f := fun k : Fin p.n => (v.x j k : ℝ))
      (fun k _ => by rcases h.hx_bin j k with h1 | h1 <;> simp [h1]) hmem
    simp only at this
    rw [h1]
    rw [hk] at this
    simpa using this
