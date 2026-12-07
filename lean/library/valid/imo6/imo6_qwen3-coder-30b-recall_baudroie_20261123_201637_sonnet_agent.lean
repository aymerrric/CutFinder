/- LIBRARY LABELS
name:       imo6_qwen3-coder-30b-recall_baudroie_20261123_201637_sonnet_agent
claim:      valid
problem:    imo6
python:     imo6_qwen3-coder-30b-recall_baudroie_20261123_201637_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut comes from the fundamental observation that in any valid solution, we must have at least N tiles - one for each row (or equivalently each column) since each row has exactly one uncovered cell (hole), and these holes cannot be covered by the same tile. The constraint ensures that the number of tile starts is at least N, which is a valid lower bound on the optimal solution value.
families:   number of strip starts; strip packing by holes; row start and end rows
labels:     number of strip starts; strip packing by holes; row start and end rows
techniques: each row has exactly one hole (sum of binaries equal to 1 gives a column with hole value 1); each column has exactly one hole, so a different row has no hole in that column; a row without a hole in column j is covered by some strip containing j (nonzero term in a sum of binaries equal to 1); a row with a hole in column j has zero cover from every strip containing j; for any two distinct rows there is a strip covering one row but not the other; strip coverage changes between consecutive rows, so the strip starts at the lower row (mid-row balance x(r+1) - x(r) - s(r+1) + t(r) = 0 with t nonnegative); first row covered by a strip forces a start there via the top-row constraint; every row has at least one start, and summing over rows (swap of sums) gives at least N starts
summary:    The cut says the total number of tile starts, summed over all strips a ≤ b and all rows, is at least N. The proof shows every row i has at least one start: it picks a neighboring row whose hole column differs, finds a strip covering row i but not that neighbor (using hole and cover constraints), then uses the top-row or mid-row balance constraint to force a start in row i, and finally swaps sums to add up N rows.
lines:      133 (proof part 121)
prover:     sonnet agent   source: imo6_qwen3-coder-30b-recall_baudroie_20261123_201637_sonnet_agent   added: 2026-12-07
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  abbrev Str (p : Params) : Finset (Fin p.N × Fin p.N)
  lemma strle {p : Params} {ab : Fin p.N × Fin p.N} (h : ab ∈ Str p) : ab.1 ≤ ab.2
  lemma pair_le_sum {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ)
  lemma exists_one {α : Type*} [Fintype α] (f : α → ℤ) (hb : ∀ a, f a = 0 ∨ f a = 1)
  lemma eq_zero_of_one {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℤ)
  lemma x_nn (hf : Feasible p v) (a b i : Fin p.N) (hab : a ≤ b) : 0 ≤ v.x a b i
  lemma s_nn (hf : Feasible p v) (a b i : Fin p.N) (hab : a ≤ b) : 0 ≤ v.s a b i
  lemma t_nn (hf : Feasible p v) (a b i : Fin p.N) (hab : a ≤ b) : 0 ≤ v.t a b i
  lemma hole_row (hf : Feasible p v) (i : Fin p.N) : ∃ j, v.h i j = 1
  lemma hole_col_ne (hf : Feasible p v) {i i' j : Fin p.N} (h : v.h i' j = 1)
  lemma cov_col (hf : Feasible p v) (i j : Fin p.N) (hij : v.h i j = 0)
  lemma cov_zero (hf : Feasible p v) (i j : Fin p.N) (hij : v.h i j = 1)
  lemma other_strip (hf : Feasible p v) {i i' : Fin p.N} (hne : i ≠ i')
  lemma mid (hf : Feasible p v) (r : ℕ) (hr : r + 1 < p.N) {a b : Fin p.N} (hab : a ≤ b)
  lemma start_row (hf : Feasible p v) (hN : 2 ≤ p.N) (i : Fin p.N)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Imo6

open BigOperators Finset

namespace EvoCut.Imo6.CutProof

/-- The number of tile starts, summed over the strips (a ≤ b) and all rows, is at least N. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∑ ab ∈ univ.filter (fun ab : Fin p.N × Fin p.N => ab.1 ≤ ab.2),
      ∑ i : Fin p.N, (v.s ab.1 ab.2 i : ℝ)) ≥ (p.N : ℝ)

private abbrev Str (p : Params) : Finset (Fin p.N × Fin p.N) :=
  univ.filter (fun ab : Fin p.N × Fin p.N => ab.1 ≤ ab.2)

private lemma strle {p : Params} {ab : Fin p.N × Fin p.N} (h : ab ∈ Str p) : ab.1 ≤ ab.2 := by
  simpa using h

private lemma pair_le_sum {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ)
    (hf : ∀ a ∈ s, 0 ≤ f a) {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    f a + f b ≤ ∑ c ∈ s, f c := by
  have hsub : ({a, b} : Finset α) ⊆ s := by
    intro c hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption
  calc f a + f b = ∑ c ∈ ({a, b} : Finset α), f c := by rw [sum_pair hab]
    _ ≤ ∑ c ∈ s, f c := sum_le_sum_of_subset_of_nonneg hsub (fun c hc _ => hf c hc)

private lemma exists_one {α : Type*} [Fintype α] (f : α → ℤ) (hb : ∀ a, f a = 0 ∨ f a = 1)
    (hs : ∑ a, f a = 1) : ∃ a, f a = 1 := by
  by_contra hne
  push_neg at hne
  have : ∑ a, f a = 0 := sum_eq_zero (fun a _ => (hb a).resolve_right (hne a))
  omega

private lemma eq_zero_of_one {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℤ)
    (hb : ∀ a, f a = 0 ∨ f a = 1) (hs : ∑ a, f a = 1) {a b : α} (ha : f a = 1) (hab : b ≠ a) :
    f b = 0 := by
  rcases hb b with h | h
  · exact h
  · have := pair_le_sum univ f (fun c _ => by rcases hb c with h | h <;> omega)
      (mem_univ a) (mem_univ b) hab.symm
    omega

section
variable {p : Params} {v : Vars p}

private lemma x_nn (hf : Feasible p v) (a b i : Fin p.N) (hab : a ≤ b) : 0 ≤ v.x a b i := by
  have := hf.hx_bin a b i hab; omega

private lemma s_nn (hf : Feasible p v) (a b i : Fin p.N) (hab : a ≤ b) : 0 ≤ v.s a b i := by
  have := hf.hs_bin a b i hab; omega

private lemma t_nn (hf : Feasible p v) (a b i : Fin p.N) (hab : a ≤ b) : 0 ≤ v.t a b i := by
  have := hf.ht_bin a b i hab; omega

private lemma hole_row (hf : Feasible p v) (i : Fin p.N) : ∃ j, v.h i j = 1 :=
  exists_one (fun j => v.h i j) (hf.hh_bin i) (hf.hrow i)

private lemma hole_col_ne (hf : Feasible p v) {i i' j : Fin p.N} (h : v.h i' j = 1)
    (hne : i ≠ i') : v.h i j = 0 :=
  eq_zero_of_one (fun i => v.h i j) (fun i => hf.hh_bin i j) (hf.hcol j) h hne

private lemma cov_col (hf : Feasible p v) (i j : Fin p.N) (hij : v.h i j = 0) :
    ∃ ab ∈ Str p, ab.1 ≤ j ∧ j ≤ ab.2 ∧ v.x ab.1 ab.2 i = 1 := by
  have hc := hf.hcover i j
  rw [hij, add_zero] at hc
  have hne : (∑ ab ∈ univ.filter (fun ab : Fin p.N × Fin p.N => ab.1 ≤ j ∧ j ≤ ab.2),
      v.x ab.1 ab.2 i) ≠ 0 := by rw [hc]; norm_num
  obtain ⟨ab, hab, hx⟩ := exists_ne_zero_of_sum_ne_zero hne
  simp only [mem_filter, mem_univ, true_and] at hab
  have := hf.hx_bin ab.1 ab.2 i (le_trans hab.1 hab.2)
  refine ⟨ab, by simpa using le_trans hab.1 hab.2, hab.1, hab.2, ?_⟩
  omega

private lemma cov_zero (hf : Feasible p v) (i j : Fin p.N) (hij : v.h i j = 1)
    (ab : Fin p.N × Fin p.N) (h1 : ab.1 ≤ j) (h2 : j ≤ ab.2) : v.x ab.1 ab.2 i = 0 := by
  have hc := hf.hcover i j
  rw [hij] at hc
  have h0 : (∑ ab ∈ univ.filter (fun ab : Fin p.N × Fin p.N => ab.1 ≤ j ∧ j ≤ ab.2),
      v.x ab.1 ab.2 i) = 0 := by omega
  refine (sum_eq_zero_iff_of_nonneg (fun ab' hab' => ?_)).1 h0 ab (by simpa using ⟨h1, h2⟩)
  simp only [mem_filter, mem_univ, true_and] at hab'
  exact x_nn hf _ _ i (le_trans hab'.1 hab'.2)

private lemma other_strip (hf : Feasible p v) {i i' : Fin p.N} (hne : i ≠ i') :
    ∃ ab ∈ Str p, v.x ab.1 ab.2 i = 1 ∧ v.x ab.1 ab.2 i' = 0 := by
  obtain ⟨j, hj⟩ := hole_row hf i'
  obtain ⟨ab, hab, h1, h2, hx⟩ := cov_col hf i j (hole_col_ne hf hj hne)
  exact ⟨ab, hab, hx, cov_zero hf i' j hj ab h1 h2⟩

private lemma mid (hf : Feasible p v) (r : ℕ) (hr : r + 1 < p.N) {a b : Fin p.N} (hab : a ≤ b) :
    v.x a b ⟨r + 1, hr⟩ - v.x a b ⟨r, by omega⟩ - v.s a b ⟨r + 1, hr⟩
      + v.t a b ⟨r, by omega⟩ = 0 :=
  hf.hmid a b ⟨r + 1, hr⟩ (by simp) hab

private lemma start_row (hf : Feasible p v) (hN : 2 ≤ p.N) (i : Fin p.N) :
    1 ≤ ∑ ab ∈ Str p, v.s ab.1 ab.2 i := by
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · obtain ⟨ab, hab, h1, _⟩ := other_strip hf (i := i) (i' := ⟨1, by omega⟩)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)
    have hi : i = first p := by ext; simp [first, h0]
    subst hi
    have hsa := hf.htop ab.1 ab.2 (strle hab)
    calc (1 : ℤ) ≤ v.s ab.1 ab.2 (first p) := by omega
      _ ≤ _ := single_le_sum (f := fun ab : Fin p.N × Fin p.N => v.s ab.1 ab.2 (first p))
          (fun c hc => s_nn hf _ _ _ (strle hc)) hab
  · obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by omega⟩
    have hi : i = ⟨m + 1, by omega⟩ := by ext; simp [hm]
    rw [hi]
    obtain ⟨ab, hab, h1, h0⟩ := other_strip hf (i := ⟨m + 1, by omega⟩) (i' := ⟨m, by omega⟩)
      (by simp [Fin.ext_iff])
    have hm' := mid hf m (by omega) (strle hab)
    have ht := t_nn hf ab.1 ab.2 ⟨m, by omega⟩ (strle hab)
    calc (1 : ℤ) ≤ v.s ab.1 ab.2 ⟨m + 1, by omega⟩ := by omega
      _ ≤ _ := single_le_sum (f := fun ab : Fin p.N × Fin p.N => v.s ab.1 ab.2 ⟨m + 1, by omega⟩)
          (fun c hc => s_nn hf _ _ _ (strle hc)) hab

end

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf
  have h : ∀ i : Fin p.N, (1 : ℤ) ≤ ∑ ab ∈ Str p, v.s ab.1 ab.2 i :=
    fun i => start_row hf p.hN2 i
  have hz : (p.N : ℤ) ≤ ∑ ab ∈ Str p, ∑ i : Fin p.N, v.s ab.1 ab.2 i := by
    rw [sum_comm]
    calc (p.N : ℤ) = ∑ _i : Fin p.N, (1 : ℤ) := by simp
      _ ≤ _ := sum_le_sum (fun i _ => h i)
  have hr : ((p.N : ℤ) : ℝ) ≤ ((∑ ab ∈ Str p, ∑ i : Fin p.N, v.s ab.1 ab.2 i : ℤ) : ℝ) := by
    exact_mod_cast hz
  simpa [Cut] using hr

end EvoCut.Imo6.CutProof
