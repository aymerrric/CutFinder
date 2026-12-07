/- LIBRARY LABELS
name:       tsp_qwen2.5-coder-14b_allemagne_20261111_000315_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen2.5-coder-14b_allemagne_20261111_000315_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The new cut aims to improve the model by introducing a constraint that ensures the total number of arcs leaving any subset of cities is at least proportional to the size of that subset. This constraint is derived from the observation that in any feasible TSP solution, the number of arcs leaving a subset of cities should be balanced with the size of that subset. Specifically, for any subset \( S \)...
families:   2-cycle elimination; subtour on node sets
labels:     balanced cut-set (in/out degree) inequalities on node pairs; generalized subtour elimination on node sets; cut-set constraints on arcs leaving/entering S
techniques: binary arc variables are nonnegative; row sums of x over a set split into arcs leaving S plus arcs inside S equal |S|; column sums split into arcs entering S plus arcs inside S equal |S|; swap order of double sums so arcs inside S cancel, giving equal outflow and inflow across the cut; if outflow of S is zero then S (or its complement) is a closed set with no arcs crossing; MTZ constraints summed over a closed set without the depot give card W <= 0 (contradiction); sum of nonnegative terms equal to zero forces each term zero; integrality turns positive cut flow into flow at least 1
summary:    The cut says that for any 2-city set S with a complement of more than one city, at least one arc leaves S and at least one arc enters S. The proof uses degree equalities to show outflow equals inflow across S, then shows that zero flow would make S or its complement (whichever excludes the depot) a closed subtour, which summing the MTZ inequalities over it rules out by a contradiction on its cardinality.
lines:      129 (proof part 115)
prover:     sonnet agent   source: tsp_qwen2.5-coder-14b_allemagne_20261111_000315_sonnet_agent   added: 2026-12-05
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma x_nonneg {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma row_split {p : Params} {v : Vars p} (h : Feasible p v) (A : Finset (Fin p.n))
  lemma col_split {p : Params} {v : Vars p} (h : Feasible p v) (A : Finset (Fin p.n))
  lemma no_closed {p : Params} {v : Vars p} (h : Feasible p v) (W : Finset (Fin p.n))
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The balanced cuts: for every 2-element subset S of cities (when S and its complement each have more than one city), at least `|S| / 2` arcs leave S and at least `|S| / 2` arcs enter S. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ S : Finset (Fin p.n), S.card = 2 →
    (1 < S.card ∧ 1 < (Finset.univ \ S).card) →
      ((((S.card / 2 : ℕ)) : ℤ) ≤ ∑ i ∈ S, ∑ j ∈ (Finset.univ \ S), v.x i j) ∧
      ((((S.card / 2 : ℕ)) : ℤ) ≤ ∑ i ∈ (Finset.univ \ S), ∑ j ∈ S, v.x i j)

private lemma x_nonneg {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n) :
    0 ≤ v.x i j := by
  rcases h.hx_bin i j with h | h <;> omega

private lemma row_split {p : Params} {v : Vars p} (h : Feasible p v) (A : Finset (Fin p.n)) :
    ∑ i ∈ A, ∑ j ∈ (Finset.univ \ A), v.x i j + ∑ i ∈ A, ∑ j ∈ A, v.x i j = (A.card : ℤ) := by
  rw [← Finset.sum_add_distrib]
  have : ∀ i ∈ A, ∑ j ∈ (Finset.univ \ A), v.x i j + ∑ j ∈ A, v.x i j = 1 := by
    intro i _
    rw [Finset.sum_sdiff (Finset.subset_univ A)]
    exact h.hout i
  rw [Finset.sum_congr rfl this]
  simp

private lemma col_split {p : Params} {v : Vars p} (h : Feasible p v) (A : Finset (Fin p.n)) :
    ∑ j ∈ A, ∑ i ∈ (Finset.univ \ A), v.x i j + ∑ j ∈ A, ∑ i ∈ A, v.x i j = (A.card : ℤ) := by
  rw [← Finset.sum_add_distrib]
  have : ∀ j ∈ A, ∑ i ∈ (Finset.univ \ A), v.x i j + ∑ i ∈ A, v.x i j = 1 := by
    intro j _
    rw [Finset.sum_sdiff (Finset.subset_univ A)]
    exact h.hin j
  rw [Finset.sum_congr rfl this]
  simp

private lemma no_closed {p : Params} {v : Vars p} (h : Feasible p v) (W : Finset (Fin p.n))
    (hd : depot p ∉ W) (hne : W.Nonempty)
    (h1 : ∀ i ∈ W, ∀ j, j ∉ W → v.x i j = 0)
    (h2 : ∀ i, i ∉ W → ∀ j ∈ W, v.x i j = 0) : False := by
  have hrow : ∀ i ∈ W, ∑ j ∈ W, v.x i j = 1 := by
    intro i hi
    rw [Finset.sum_subset (Finset.subset_univ W) (fun j _ hj => h1 i hi j hj)]
    exact h.hout i
  have hcol : ∀ j ∈ W, ∑ i ∈ W, v.x i j = 1 := by
    intro j hj
    rw [Finset.sum_subset (Finset.subset_univ W) (fun i _ hi => h2 i hi j hj)]
    exact h.hin j
  have e1 : ∑ i ∈ W, ∑ j ∈ W, v.x i j * v.u j = ∑ j ∈ W, v.u j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_mul, hcol j hj, one_mul]
  have e2 : ∑ i ∈ W, ∑ j ∈ W, v.x i j * v.u i = ∑ i ∈ W, v.u i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_mul, hrow i hi, one_mul]
  have key : ∀ i ∈ W, ∀ j ∈ W, v.x i j ≤ v.x i j * v.u j - v.x i j * v.u i := by
    intro i hi j hj
    rcases h.hx_bin i j with hx | hx
    · rw [hx]; simp
    · have hij : i ≠ j := by
        rintro rfl
        rw [h.hx_self] at hx; omega
      have := h.hmtz i j (fun e => hd (e ▸ hi)) (fun e => hd (e ▸ hj)) hij
      rw [hx] at this ⊢
      linarith
  have hsum : ∑ i ∈ W, ∑ j ∈ W, v.x i j ≤
      ∑ i ∈ W, ∑ j ∈ W, (v.x i j * v.u j - v.x i j * v.u i) :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => key i hi j hj
  have hl : ∑ i ∈ W, ∑ j ∈ W, v.x i j = (W.card : ℤ) := by
    rw [Finset.sum_congr rfl hrow]; simp
  simp only [Finset.sum_sub_distrib] at hsum
  rw [e1, e2] at hsum
  have : 0 < W.card := Finset.card_pos.mpr hne
  omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h S hS _
  have hT : 1 < (Finset.univ \ S).card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simp at this; have := p.hn; omega
  have hr := row_split h S
  have hc := col_split h S
  have hcomm : ∑ j ∈ S, ∑ i ∈ S, v.x i j = ∑ i ∈ S, ∑ j ∈ S, v.x i j := Finset.sum_comm
  have hcomm2 : ∑ j ∈ S, ∑ i ∈ (Finset.univ \ S), v.x i j
      = ∑ i ∈ (Finset.univ \ S), ∑ j ∈ S, v.x i j := Finset.sum_comm
  rw [hcomm] at hc
  rw [hcomm2] at hc
  have hnn1 : 0 ≤ ∑ i ∈ S, ∑ j ∈ (Finset.univ \ S), v.x i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => x_nonneg h i j
  have hnn2 : 0 ≤ ∑ i ∈ (Finset.univ \ S), ∑ j ∈ S, v.x i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => x_nonneg h i j
  have hq : S.card / 2 = 1 := by rw [hS]
  rw [hq]
  have hab : ∑ i ∈ S, ∑ j ∈ (Finset.univ \ S), v.x i j
      = ∑ i ∈ (Finset.univ \ S), ∑ j ∈ S, v.x i j := by omega
  by_cases ha : 0 < ∑ i ∈ S, ∑ j ∈ (Finset.univ \ S), v.x i j
  · constructor <;> push_cast <;> omega
  · exfalso
    have a0 : ∑ i ∈ S, ∑ j ∈ (Finset.univ \ S), v.x i j = 0 := by omega
    have b0 : ∑ i ∈ (Finset.univ \ S), ∑ j ∈ S, v.x i j = 0 := by omega
    have z1 : ∀ i ∈ S, ∀ j ∈ (Finset.univ \ S), v.x i j = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
        fun j _ => x_nonneg h i j)] at a0
      intro i hi
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => x_nonneg h i j)).1 (a0 i hi)
    have z2 : ∀ i ∈ (Finset.univ \ S), ∀ j ∈ S, v.x i j = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
        fun j _ => x_nonneg h i j)] at b0
      intro i hi
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => x_nonneg h i j)).1 (b0 i hi)
    by_cases hd : depot p ∈ S
    · refine no_closed h (Finset.univ \ S) (by simp [hd]) (Finset.card_pos.mp (by omega)) ?_ ?_
      · intro i hi j hj
        apply z2 i hi j
        by_contra hjS
        exact hj (by simp [hjS])
      · intro i hi j hj
        apply z1 i _ j hj
        by_contra hiS
        exact hi (by simp [hiS])
    · refine no_closed h S hd (Finset.card_pos.mp (by omega)) ?_ ?_
      · intro i hi j hj
        exact z1 i hi j (by simp [hj])
      · intro i hi j hj
        exact z2 i (by simp [hi]) j hj
