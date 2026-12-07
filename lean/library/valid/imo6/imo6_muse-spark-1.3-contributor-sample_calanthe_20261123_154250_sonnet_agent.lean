/- LIBRARY LABELS
name:       imo6_muse-spark-1.3-contributor-sample_calanthe_20261123_154250_sonnet_agent
claim:      valid
problem:    imo6
python:     imo6_muse-spark-1.3-contributor-sample_calanthe_20261123_154250_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Any feasible tiling has at least one start in every row, so at least N tiles, but N is impossible for N>2: with exactly one start per row the first row is a single width N-1 strip missing only its edge hole, hence it contains the second row's hole in a different column and cannot continue, so the second row also starts its single strip, and by induction every tile is 1x(N-1) and every hole is on t...
families:   number of strip starts; row start and end rows; strip packing by holes
labels:     tile-start lower bound (total strip starts at least N+1); strip start counting cut; row-wise start/termination counting (flow-balance of tile starts and ends); hole-based covering argument (permutation hole per row/column)
techniques: a sum of binaries equal to 1 has exactly one nonzero term; two distinct nonnegative terms sum to at most the total (pair_le_sum); each row's cover constraint forces some strip to cover a non-hole column; for two distinct rows, a strip covers one row but not the other (other_strip); mid-row balance x[r+1] - x[r] - s[r+1] + t[r] = 0 gives a start at row r+1 or an end at row r; telescoping the balance over strips: A_r + sum of T_k = sum of S_k up to row r; each row has at least one start and each non-final row at least one end, so total starts at least N, with equality forcing every row to have exactly one start; contradiction by a counting argument: with equality, a row's hole lies in column 1 and the two strips covering columns 0 and N-1 must be distinct, giving two active strips versus at most one
summary:    The cut says that when N > 2 the total number of tile starts summed over all strips and rows is at least N + 1. The proof assumes the total is at most N, shows via the row-balance equations and the existence of other covering strips that every row has at least one start (so exactly one each) and every non-final row has at least one end, then telescopes to bound the active strips at some row by 1, which contradicts the hole's neighbours needing two distinct covering strips (or one strip covering the hole).
lines:      223 (proof part 209)
prover:     sonnet agent   source: imo6_muse-spark-1.3-contributor-sample_calanthe_20261123_154250_sonnet_agent   added: 2026-12-02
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
  lemma hole_col (hf : Feasible p v) (j : Fin p.N) : ∃ i, v.h i j = 1
  lemma hole_col_ne (hf : Feasible p v) {i i' j : Fin p.N} (h : v.h i' j = 1)
  lemma hole_row_ne (hf : Feasible p v) {i j j' : Fin p.N} (h : v.h i j = 1)
  lemma cov_col (hf : Feasible p v) (i j : Fin p.N) (hij : v.h i j = 0)
  lemma cov_zero (hf : Feasible p v) (i j : Fin p.N) (hij : v.h i j = 1)
  lemma other_strip (hf : Feasible p v) {i i' : Fin p.N} (hne : i ≠ i')
  lemma mid (hf : Feasible p v) (r : ℕ) (hr : r + 1 < p.N) {a b : Fin p.N} (hab : a ≤ b)
  def An (v : Vars p) (n : ℕ) : ℤ
  def Sn (v : Vars p) (n : ℕ) : ℤ
  def Tn (v : Vars p) (n : ℕ) : ℤ
  lemma An_eq {n : ℕ} (h : n < p.N)
  lemma Sn_eq {n : ℕ} (h : n < p.N)
  lemma Tn_eq {n : ℕ} (h : n < p.N)
  lemma tele (hf : Feasible p v) : ∀ r, r < p.N →
  lemma Sn_ge (hf : Feasible p v) (hN : 3 ≤ p.N) (k : ℕ) (hk : k < p.N)
  lemma Tn_ge (hf : Feasible p v) (k : ℕ) (hk : k + 1 < p.N) : 1 ≤ Tn v k
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Imo6

open BigOperators Finset

namespace EvoCut.Imo6.CutProof

/-- The cut: when N > 2, the total number of tile starts (sum of s over strips and rows) is at least N + 1. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  p.N > 2 →
    ((p.N : ℝ) + 1 ≤
      ∑ ab ∈ univ.filter (fun ab : Fin p.N × Fin p.N => ab.1 ≤ ab.2),
        ∑ i : Fin p.N, (v.s ab.1 ab.2 i : ℝ))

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

private lemma hole_col (hf : Feasible p v) (j : Fin p.N) : ∃ i, v.h i j = 1 :=
  exists_one (fun i => v.h i j) (fun i => hf.hh_bin i j) (hf.hcol j)

private lemma hole_col_ne (hf : Feasible p v) {i i' j : Fin p.N} (h : v.h i' j = 1)
    (hne : i ≠ i') : v.h i j = 0 :=
  eq_zero_of_one (fun i => v.h i j) (fun i => hf.hh_bin i j) (hf.hcol j) h hne

private lemma hole_row_ne (hf : Feasible p v) {i j j' : Fin p.N} (h : v.h i j = 1)
    (hne : j' ≠ j) : v.h i j' = 0 :=
  eq_zero_of_one (fun j => v.h i j) (hf.hh_bin i) (hf.hrow i) h hne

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

private def An (v : Vars p) (n : ℕ) : ℤ :=
  if h : n < p.N then ∑ ab ∈ Str p, v.x ab.1 ab.2 ⟨n, h⟩ else 0
private def Sn (v : Vars p) (n : ℕ) : ℤ :=
  if h : n < p.N then ∑ ab ∈ Str p, v.s ab.1 ab.2 ⟨n, h⟩ else 0
private def Tn (v : Vars p) (n : ℕ) : ℤ :=
  if h : n < p.N then ∑ ab ∈ Str p, v.t ab.1 ab.2 ⟨n, h⟩ else 0

private lemma An_eq {n : ℕ} (h : n < p.N) :
    An v n = ∑ ab ∈ Str p, v.x ab.1 ab.2 ⟨n, h⟩ := by simp [An, h]
private lemma Sn_eq {n : ℕ} (h : n < p.N) :
    Sn v n = ∑ ab ∈ Str p, v.s ab.1 ab.2 ⟨n, h⟩ := by simp [Sn, h]
private lemma Tn_eq {n : ℕ} (h : n < p.N) :
    Tn v n = ∑ ab ∈ Str p, v.t ab.1 ab.2 ⟨n, h⟩ := by simp [Tn, h]

private lemma tele (hf : Feasible p v) : ∀ r, r < p.N →
    An v r + ∑ k ∈ range r, Tn v k = ∑ k ∈ range (r + 1), Sn v k
  | 0, h0 => by
    rw [range_zero, sum_empty, add_zero, zero_add, range_one, sum_singleton]
    rw [An_eq h0, Sn_eq h0]
    refine sum_congr rfl (fun ab hab => ?_)
    have := hf.htop ab.1 ab.2 (strle hab)
    simp only [first] at this
    omega
  | r + 1, hr => by
    have ih := tele hf r (by omega)
    have hm : ∑ ab ∈ Str p, (v.x ab.1 ab.2 ⟨r + 1, hr⟩ - v.x ab.1 ab.2 ⟨r, by omega⟩
        - v.s ab.1 ab.2 ⟨r + 1, hr⟩ + v.t ab.1 ab.2 ⟨r, by omega⟩) = 0 :=
      sum_eq_zero (fun ab hab => mid hf r hr (strle hab))
    simp only [sum_add_distrib, sum_sub_distrib] at hm
    rw [← An_eq hr, ← An_eq (by omega : r < p.N), ← Sn_eq hr, ← Tn_eq (by omega : r < p.N)] at hm
    rw [sum_range_succ (fun k => Tn v k) r, sum_range_succ (fun k => Sn v k) (r + 1)]
    omega

private lemma Sn_ge (hf : Feasible p v) (hN : 3 ≤ p.N) (k : ℕ) (hk : k < p.N) :
    1 ≤ Sn v k := by
  rw [Sn_eq hk]
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · obtain ⟨ab, hab, h1, _⟩ := other_strip hf (i := ⟨0, hk⟩) (i' := ⟨1, by omega⟩)
      (by simp [Fin.ext_iff])
    have hsa := hf.htop ab.1 ab.2 (strle hab)
    simp only [first] at hsa
    calc (1 : ℤ) ≤ v.s ab.1 ab.2 ⟨0, hk⟩ := by omega
      _ ≤ _ := single_le_sum (f := fun ab : Fin p.N × Fin p.N => v.s ab.1 ab.2 ⟨0, hk⟩)
          (fun c hc => s_nn hf _ _ _ (strle hc)) hab
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨ab, hab, h1, h0⟩ := other_strip hf (i := ⟨m + 1, hk⟩) (i' := ⟨m, by omega⟩)
      (by simp [Fin.ext_iff])
    have hm := mid hf m hk (strle hab)
    have ht := t_nn hf ab.1 ab.2 ⟨m, by omega⟩ (strle hab)
    calc (1 : ℤ) ≤ v.s ab.1 ab.2 ⟨m + 1, hk⟩ := by omega
      _ ≤ _ := single_le_sum (f := fun ab : Fin p.N × Fin p.N => v.s ab.1 ab.2 ⟨m + 1, hk⟩)
          (fun c hc => s_nn hf _ _ _ (strle hc)) hab

private lemma Tn_ge (hf : Feasible p v) (k : ℕ) (hk : k + 1 < p.N) : 1 ≤ Tn v k := by
  rw [Tn_eq (by omega : k < p.N)]
  obtain ⟨ab, hab, h1, h0⟩ := other_strip hf (i := ⟨k, by omega⟩) (i' := ⟨k + 1, hk⟩)
    (by simp [Fin.ext_iff])
  have hm := mid hf k hk (strle hab)
  have hs := s_nn hf ab.1 ab.2 ⟨k + 1, hk⟩ (strle hab)
  calc (1 : ℤ) ≤ v.t ab.1 ab.2 ⟨k, by omega⟩ := by omega
    _ ≤ _ := single_le_sum (f := fun ab : Fin p.N × Fin p.N => v.t ab.1 ab.2 ⟨k, by omega⟩)
        (fun c hc => t_nn hf _ _ _ (strle hc)) hab

end

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf hN0
  have hN : 3 ≤ p.N := hN0
  by_contra hlt
  have hz : ∑ ab ∈ Str p, ∑ i : Fin p.N, v.s ab.1 ab.2 i ≤ (p.N : ℤ) := by
    have : ¬ ((p.N : ℤ) + 1 ≤ ∑ ab ∈ Str p, ∑ i : Fin p.N, v.s ab.1 ab.2 i) :=
      fun h => hlt (by exact_mod_cast h)
    omega
  have htot : ∑ ab ∈ Str p, ∑ i : Fin p.N, v.s ab.1 ab.2 i = ∑ k ∈ range p.N, Sn v k := by
    rw [sum_comm, ← Fin.sum_univ_eq_sum_range (fun k => Sn v k) p.N]
    refine sum_congr rfl (fun i _ => ?_)
    rw [Sn_eq i.isLt]
  have hS1 : ∀ k < p.N, Sn v k = 1 := by
    have hnn : ∀ k ∈ range p.N, 0 ≤ Sn v k - 1 := fun k hk => by
      have := Sn_ge hf hN k (mem_range.1 hk); omega
    have hsum : ∑ k ∈ range p.N, (Sn v k - 1) = 0 := by
      apply le_antisymm _ (sum_nonneg hnn)
      rw [sum_sub_distrib]
      simp
      omega
    intro k hk
    have := (sum_eq_zero_iff_of_nonneg hnn).1 hsum k (mem_range.2 hk)
    omega
  obtain ⟨r, hr1⟩ := hole_col hf (⟨1, by omega⟩ : Fin p.N)
  have ht := tele hf r.val r.isLt
  have hSr : ∑ k ∈ range (r.val + 1), Sn v k = r.val + 1 := by
    rw [sum_congr rfl (fun k hk => hS1 k (by have := mem_range.1 hk; omega))]
    simp
  have hTr : (r.val : ℤ) ≤ ∑ k ∈ range r.val, Tn v k := by
    have := sum_le_sum (s := range r.val) (f := fun _ => (1 : ℤ)) (g := fun k => Tn v k)
      (fun k hk => Tn_ge hf k (by have := mem_range.1 hk; have := r.isLt; omega))
    simpa using this
  have hAr : ∑ ab ∈ Str p, v.x ab.1 ab.2 r ≤ 1 := by
    have := An_eq (v := v) r.isLt
    have h2 : An v r.val ≤ 1 := by omega
    simpa using this ▸ h2
  have hc0 : v.h r ⟨0, by omega⟩ = 0 := hole_row_ne hf hr1 (by simp [Fin.ext_iff])
  have hcl : v.h r ⟨p.N - 1, by omega⟩ = 0 :=
    hole_row_ne hf hr1 (by simp [Fin.ext_iff]; omega)
  obtain ⟨P, hP, hP1, hP2, hPx⟩ := cov_col hf r _ hc0
  obtain ⟨Q, hQ, hQ1, hQ2, hQx⟩ := cov_col hf r _ hcl
  by_cases hPQ : P = Q
  · subst hPQ
    have h1 : P.1 ≤ ⟨1, by omega⟩ := le_trans hP1 (by simp [Fin.le_def])
    have h2 : (⟨1, by omega⟩ : Fin p.N) ≤ P.2 := le_trans (by simp [Fin.le_def]; omega) hQ2
    have := cov_zero hf r _ hr1 P h1 h2
    omega
  · have := pair_le_sum (Str p) (fun ab => v.x ab.1 ab.2 r)
      (fun c hc => x_nn hf _ _ _ (strle hc)) hP hQ hPQ
    simp only at this
    omega

end EvoCut.Imo6.CutProof
