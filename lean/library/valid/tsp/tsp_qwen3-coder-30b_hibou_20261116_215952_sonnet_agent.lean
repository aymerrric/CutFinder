/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_hibou_20261116_215952_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_hibou_20261116_215952_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       I'll create a simpler and more efficient hybrid cut that focuses on the most effective constraint from parent 2 (2-cycle elimination) while adding just enough subtour elimination to be effective. Instead of generating constraints for all subsets which caused timeouts, I'll implement a targeted approach using only a few carefully chosen constraints that capture the essence of both parents' ideas wi...
families:   2-cycle elimination
labels:     2-cycle elimination; 2-node set cut-set (degree-based subtour elimination for pairs); cut-set constraints on node pairs
techniques: a node has at most one incoming arc, so two predecessors of the same node coincide; binary arc variables are nonnegative and take values 0 or 1; a 2-cycle between a and b contradicts MTZ position strictly increasing along arcs when neither node is the depot; when one of the pair is the depot, take the non-pair city with maximal MTZ position; it has an outgoing arc to a city outside the pair, giving an MTZ contradiction; every city outside the pair has an outgoing arc, and that arc cannot lead into a or b without violating in-degree uniqueness; split the sum over cities outside {a,b} as the total minus the terms for a and b; out-degree and in-degree equal to 1 give crossing arcs = 4 minus arcs within the pair, and no self-loops with x_ab + x_ba <= 1 yields at least 2; linear arithmetic (omega) closes the final counting
summary:    The cut forbids 2-cycles x_ij + x_ji <= 1 and requires at least 2 arcs crossing between any pair {a,b} and the remaining cities. The proof first shows 2-cycles are impossible using MTZ position inequalities (with a max-position argument when the depot is in the pair), then rewrites the crossing sum via in/out-degree equalities as 4 minus the arcs inside the pair, and finishes by linear arithmetic.
lines:      108 (proof part 93)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_hibou_20261116_215952_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma x_nn {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n) : 0 ≤ v.x i j
  lemma in_uniq {p : Params} {v : Vars p} (h : Feasible p v) {i j k : Fin p.n}
  lemma no2 {p : Params} {v : Vars p} (h : Feasible p v) {a b : Fin p.n} (hab : a ≠ b)
  lemma sub_sum {p : Params} (f : Fin p.n → ℤ) {a b : Fin p.n} (hab : a ≠ b)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The Python cut: 2-cycle elimination on pairs `i < j`, plus, for every pair `{a, b}`, at least 2 arcs crossing between the pair and the other cities. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ a b : Fin p.n, a < b → 2 ≤ p.n - 2 →
    (2 : ℤ) ≤ ∑ i ∈ ({a, b} : Finset (Fin p.n)),
      ∑ j ∈ (Finset.univ.filter (fun j : Fin p.n => j ∉ ({a, b} : Finset (Fin p.n)))),
        (v.x i j + v.x j i))

private lemma x_nn {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n) : 0 ≤ v.x i j := by
  rcases h.hx_bin i j with h | h <;> omega

private lemma in_uniq {p : Params} {v : Vars p} (h : Feasible p v) {i j k : Fin p.n}
    (hj : v.x j i = 1) (hk : v.x k i = 1) : j = k := by
  by_contra hne
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => v.x l i)
    (Finset.subset_univ ({j, k} : Finset (Fin p.n))) (fun l _ _ => x_nn h l i)
  rw [Finset.sum_pair hne, h.hin i] at this
  simp only [hj, hk] at this
  omega

private lemma no2 {p : Params} {v : Vars p} (h : Feasible p v) {a b : Fin p.n} (hab : a ≠ b)
    (h1 : v.x a b = 1) (h2 : v.x b a = 1) : False := by
  by_cases hd : a = depot p ∨ b = depot p
  · have key : ∀ r : Fin p.n, r ≠ a → r ≠ b → ∃ s : Fin p.n, s ≠ a ∧ s ≠ b ∧ v.x r s = 1 := by
      intro r hra hrb
      have hs : (∑ j, v.x r j) ≠ 0 := by rw [h.hout r]; norm_num
      obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
      have hs1 : v.x r s = 1 := by rcases h.hx_bin r s with h | h <;> omega
      refine ⟨s, ?_, ?_, hs1⟩
      · rintro rfl; exact hrb (in_uniq h hs1 h2)
      · rintro rfl; exact hra (in_uniq h hs1 h1)
    have hne : (Finset.univ.filter (fun r : Fin p.n => r ≠ a ∧ r ≠ b)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      have hsub : (Finset.univ : Finset (Fin p.n)) ⊆ {a, b} := by
        intro r _
        by_cases hra : r = a
        · simp [hra]
        · by_cases hrb : r = b
          · simp [hrb]
          · exact absurd ⟨hra, hrb⟩ (hemp (Finset.mem_univ r))
      have := Finset.card_le_card hsub
      have h2c := Finset.card_le_two (a := a) (b := b)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      have := p.hn
      omega
    obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image _ v.u hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hmax
    obtain ⟨s, hsa, hsb, hrs⟩ := key r hr.1 hr.2
    have hrd : r ≠ depot p := by rintro rfl; rcases hd with h | h <;> simp_all
    have hsd : s ≠ depot p := by rintro rfl; rcases hd with h | h <;> simp_all
    have hrsne : r ≠ s := by rintro rfl; have := h.hx_self r; omega
    have m := h.hmtz r s hrd hsd hrsne
    have := hmax s ⟨hsa, hsb⟩
    rw [hrs] at m
    omega
  · push_neg at hd
    have m1 := h.hmtz a b hd.1 hd.2 hab
    have m2 := h.hmtz b a hd.2 hd.1 hab.symm
    rw [h1] at m1
    rw [h2] at m2
    omega

private lemma sub_sum {p : Params} (f : Fin p.n → ℤ) {a b : Fin p.n} (hab : a ≠ b) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin p.n => j ∉ ({a, b} : Finset (Fin p.n))), f j
      = ∑ j, f j - f a - f b := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin p.n => j ∉ ({a, b} : Finset (Fin p.n))) f
  have hf : Finset.univ.filter (fun j : Fin p.n => ¬ (j ∉ ({a, b} : Finset (Fin p.n)))) = {a, b} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  rw [hf, Finset.sum_pair hab] at h
  linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have h2 : ∀ i j : Fin p.n, i ≠ j → v.x i j + v.x j i ≤ 1 := by
    intro i j hij
    have hb1 := h.hx_bin i j
    have hb2 := h.hx_bin j i
    by_contra hc
    have e1 : v.x i j = 1 := by omega
    have e2 : v.x j i = 1 := by omega
    exact no2 h hij e1 e2
  refine ⟨fun i j hij => h2 i j (ne_of_lt hij), ?_⟩
  intro a b hab _
  have hne : a ≠ b := ne_of_lt hab
  rw [Finset.sum_pair hne]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [sub_sum (fun j => v.x a j) hne, sub_sum (fun j => v.x b j) hne,
    sub_sum (fun j => v.x j a) hne, sub_sum (fun j => v.x j b) hne]
  have e1 := h.hout a
  have e2 := h.hout b
  have e3 := h.hin a
  have e4 := h.hin b
  have s1 := h.hx_self a
  have s2 := h.hx_self b
  have := h2 a b hne
  simp only [e1, e2, e3, e4]
  omega

end EvoCut.Tsp.CutProof
