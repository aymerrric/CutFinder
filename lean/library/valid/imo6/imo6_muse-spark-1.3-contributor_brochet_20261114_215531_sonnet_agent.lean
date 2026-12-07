/- LIBRARY LABELS
name:       imo6_muse-spark-1.3-contributor_brochet_20261114_215531_sonnet_agent
claim:      valid
problem:    imo6
python:     imo6_muse-spark-1.3-contributor_brochet_20261114_215531_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Both parents use the hole-distinctness cap sum_i x[a,b,i]<=N-w, Parent1 for all strips and Parent2 only for the widest w>=N-2, while Parent2 adds tiles>=N from a neighbour-hole argument. A tile covering (i,p) where p is the hole of row i-1 is inactive in row i-1 so must start in i, and similarly covering (i,r) with r the hole of row i+1 must end in i, so for N>=2 every row contains at least one st...
families:   row start and end rows; strip packing by holes
labels:     row start/end coverage (every row has a strip start and a strip end); strip capacity bound for wide strips (width ≥ N-4); hole-based strip packing cut sum_i x_{a,b,i} ≤ N - width; start/end linking via strip boundary indicators s and t
techniques: a row with a hole in a column has a covering strip containing that column; a sum of binaries equal to 1 has one nonzero term, and the others are zero; each hole column contains exactly one hole, so a different row has no hole there; a strip covering a column forces x = 0 for any row whose hole is in that column; a row i differing from row i' has a strip with x_i = 1 and x_{i'} = 0; the middle-row balance x_{r+1} - x_r - s_{r+1} + t_r = 0 turns an x jump into a start or an end; the first row start and last row end are forced by the top and bottom boundary constraints; each row's x is at most its hole mass outside the strip columns, and the hole totals over rows equal the number of columns outside the strip
summary:    The cut says that when N ≥ 2 every row has at least one strip start and at least one strip end, and that any strip [a,b] of width at least N-4 is used by at most N minus its width rows. The proof finds a row-neighbor strip where x jumps from 0 to 1 and uses the middle balance equation (or the top/bottom boundary constraints) to get s or t equal to 1, and for the capacity bound shows each row using the strip has its hole outside [a,b], then sums over rows with the column-hole equalities to count at most N minus width columns.
lines:      186 (proof part 168)
prover:     sonnet agent   source: imo6_muse-spark-1.3-contributor_brochet_20261114_215531_sonnet_agent   added: 2026-12-02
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
  lemma end_row (hf : Feasible p v) (hN : 2 ≤ p.N) (i : Fin p.N)
  lemma wide_cap (hf : Feasible p v) (a b : Fin p.N) (hab : a ≤ b)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Imo6

open BigOperators Finset

namespace EvoCut.Imo6.CutProof

/-- The cut: for N ≥ 2 every row has a start and an end; strips of width w ≥ N-4 satisfy sum_i x ≤ N-w. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (2 ≤ p.N →
    ∀ i : Fin p.N,
      (1 ≤ ∑ ab ∈ univ.filter (fun ab : Fin p.N × Fin p.N => ab.1 ≤ ab.2), v.s ab.1 ab.2 i) ∧
      (1 ≤ ∑ ab ∈ univ.filter (fun ab : Fin p.N × Fin p.N => ab.1 ≤ ab.2), v.t ab.1 ab.2 i))
  ∧
  (∀ a b : Fin p.N, a ≤ b →
    ((b.val : ℤ) - (a.val : ℤ) + 1 ≥ (p.N : ℤ) - 4) →
      (∑ i : Fin p.N, v.x a b i) ≤ (p.N : ℤ) - ((b.val : ℤ) - (a.val : ℤ) + 1))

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

private lemma end_row (hf : Feasible p v) (hN : 2 ≤ p.N) (i : Fin p.N) :
    1 ≤ ∑ ab ∈ Str p, v.t ab.1 ab.2 i := by
  by_cases hl : i.val + 1 < p.N
  · obtain ⟨ab, hab, h1, h0⟩ := other_strip hf (i := i) (i' := ⟨i.val + 1, hl⟩)
      (by intro h; have := congrArg Fin.val h; simp at this)
    have hm := mid hf i.val hl (strle hab)
    have hs := s_nn hf ab.1 ab.2 ⟨i.val + 1, hl⟩ (strle hab)
    have hi : (⟨i.val, by omega⟩ : Fin p.N) = i := Fin.eta i _
    rw [hi] at hm
    calc (1 : ℤ) ≤ v.t ab.1 ab.2 i := by omega
      _ ≤ _ := single_le_sum (f := fun ab : Fin p.N × Fin p.N => v.t ab.1 ab.2 i)
          (fun c hc => t_nn hf _ _ _ (strle hc)) hab
  · have hi : i = last p := by ext; simp [last]; omega
    subst hi
    obtain ⟨ab, hab, h1, _⟩ := other_strip hf (i := last p) (i' := ⟨p.N - 2, by omega⟩)
      (by intro h; have := congrArg Fin.val h; simp [last] at this; omega)
    have hb := hf.hbottom ab.1 ab.2 (strle hab)
    calc (1 : ℤ) ≤ v.t ab.1 ab.2 (last p) := by omega
      _ ≤ _ := single_le_sum (f := fun ab : Fin p.N × Fin p.N => v.t ab.1 ab.2 (last p))
          (fun c hc => t_nn hf _ _ _ (strle hc)) hab

private lemma wide_cap (hf : Feasible p v) (a b : Fin p.N) (hab : a ≤ b) :
    (∑ i : Fin p.N, v.x a b i) ≤ (p.N : ℤ) - ((b.val : ℤ) - (a.val : ℤ) + 1) := by
  classical
  set T : Finset (Fin p.N) := univ.filter (fun j => ¬ (a ≤ j ∧ j ≤ b)) with hT
  have h1 : ∀ i : Fin p.N, v.x a b i ≤ ∑ j ∈ T, v.h i j := by
    intro i
    rcases hf.hx_bin a b i hab with h | h
    · rw [h]
      exact sum_nonneg (fun j _ => by have := hf.hh_bin i j; omega)
    · obtain ⟨j, hj⟩ := hole_row hf i
      have hjT : j ∈ T := by
        rw [hT, mem_filter]
        refine ⟨mem_univ _, fun hh => ?_⟩
        have := cov_zero hf i j hj (a, b) hh.1 hh.2
        simp only at this; omega
      rw [h]
      calc (1 : ℤ) = v.h i j := hj.symm
        _ ≤ _ := single_le_sum (f := fun j => v.h i j)
            (fun c _ => by have := hf.hh_bin i c; show 0 ≤ v.h i c; omega) hjT
  have h2 : ∑ i : Fin p.N, ∑ j ∈ T, v.h i j = (T.card : ℤ) := by
    rw [sum_comm]
    rw [sum_congr rfl (fun j _ => hf.hcol j)]
    simp
  have h3 : T.card + (Finset.Icc a b).card = p.N := by
    have : univ.filter (fun j : Fin p.N => a ≤ j ∧ j ≤ b) = Finset.Icc a b := by
      ext j; simp [Finset.mem_Icc]
    have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin p.N)))
      (fun j : Fin p.N => a ≤ j ∧ j ≤ b)
    rw [this] at h4
    simpa [hT, add_comm] using h4
  have h5 : (Finset.Icc a b).card = b.val + 1 - a.val := by simp
  have hab' : a.val ≤ b.val := hab
  calc (∑ i : Fin p.N, v.x a b i) ≤ ∑ i : Fin p.N, ∑ j ∈ T, v.h i j := sum_le_sum (fun i _ => h1 i)
    _ = T.card := h2
    _ ≤ _ := by omega

end

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf
  exact ⟨fun hN i => ⟨start_row hf hN i, end_row hf hN i⟩, fun a b hab _ => wide_cap hf a b hab⟩
