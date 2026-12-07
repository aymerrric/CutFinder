/-
Shared lemmas, IMO6. Holes form a permutation, coverage of rows and columns, counting strip starts and ends.
Taken from these library proofs (with what they depend on) and compiled together:
  valid/imo6/imo6_muse-spark-1.3-contributor-recall_encyclia_20261123_154300_sonnet_agent.lean
Copy what you need into your proof, with the definitions it uses; do not import this file.
-/
import Mathlib.Tactic
import EvoCut.Problems.Imo6

open BigOperators Finset

namespace EvoCut.Imo6.CutProof

abbrev Str (p : Params) : Finset (Fin p.N × Fin p.N) :=
  univ.filter (fun ab : Fin p.N × Fin p.N => ab.1 ≤ ab.2)

lemma strle {p : Params} {ab : Fin p.N × Fin p.N} (h : ab ∈ Str p) : ab.1 ≤ ab.2 := by
  simpa using h

lemma pair_le_sum {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ)
    (hf : ∀ a ∈ s, 0 ≤ f a) {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    f a + f b ≤ ∑ c ∈ s, f c := by
  have hsub : ({a, b} : Finset α) ⊆ s := by
    intro c hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption
  calc f a + f b = ∑ c ∈ ({a, b} : Finset α), f c := by rw [sum_pair hab]
    _ ≤ ∑ c ∈ s, f c := sum_le_sum_of_subset_of_nonneg hsub (fun c hc _ => hf c hc)

lemma exists_one {α : Type*} [Fintype α] (f : α → ℤ) (hb : ∀ a, f a = 0 ∨ f a = 1)
    (hs : ∑ a, f a = 1) : ∃ a, f a = 1 := by
  by_contra hne
  push_neg at hne
  have : ∑ a, f a = 0 := sum_eq_zero (fun a _ => (hb a).resolve_right (hne a))
  omega

lemma eq_zero_of_one {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℤ)
    (hb : ∀ a, f a = 0 ∨ f a = 1) (hs : ∑ a, f a = 1) {a b : α} (ha : f a = 1) (hab : b ≠ a) :
    f b = 0 := by
  rcases hb b with h | h
  · exact h
  · have := pair_le_sum univ f (fun c _ => by rcases hb c with h | h <;> omega)
      (mem_univ a) (mem_univ b) hab.symm
    omega

section

variable {p : Params} {v : Vars p}

lemma x_nn (hf : Feasible p v) (a b i : Fin p.N) (hab : a ≤ b) : 0 ≤ v.x a b i := by
  have := hf.hx_bin a b i hab; omega

lemma s_nn (hf : Feasible p v) (a b i : Fin p.N) (hab : a ≤ b) : 0 ≤ v.s a b i := by
  have := hf.hs_bin a b i hab; omega

lemma t_nn (hf : Feasible p v) (a b i : Fin p.N) (hab : a ≤ b) : 0 ≤ v.t a b i := by
  have := hf.ht_bin a b i hab; omega

lemma hole_row (hf : Feasible p v) (i : Fin p.N) : ∃ j, v.h i j = 1 :=
  exists_one (fun j => v.h i j) (hf.hh_bin i) (hf.hrow i)

lemma hole_col (hf : Feasible p v) (j : Fin p.N) : ∃ i, v.h i j = 1 :=
  exists_one (fun i => v.h i j) (fun i => hf.hh_bin i j) (hf.hcol j)

lemma hole_col_ne (hf : Feasible p v) {i i' j : Fin p.N} (h : v.h i' j = 1)
    (hne : i ≠ i') : v.h i j = 0 :=
  eq_zero_of_one (fun i => v.h i j) (fun i => hf.hh_bin i j) (hf.hcol j) h hne

lemma hole_row_ne (hf : Feasible p v) {i j j' : Fin p.N} (h : v.h i j = 1)
    (hne : j' ≠ j) : v.h i j' = 0 :=
  eq_zero_of_one (fun j => v.h i j) (hf.hh_bin i) (hf.hrow i) h hne

lemma cov_col (hf : Feasible p v) (i j : Fin p.N) (hij : v.h i j = 0) :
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

lemma cov_zero (hf : Feasible p v) (i j : Fin p.N) (hij : v.h i j = 1)
    (ab : Fin p.N × Fin p.N) (h1 : ab.1 ≤ j) (h2 : j ≤ ab.2) : v.x ab.1 ab.2 i = 0 := by
  have hc := hf.hcover i j
  rw [hij] at hc
  have h0 : (∑ ab ∈ univ.filter (fun ab : Fin p.N × Fin p.N => ab.1 ≤ j ∧ j ≤ ab.2),
      v.x ab.1 ab.2 i) = 0 := by omega
  refine (sum_eq_zero_iff_of_nonneg (fun ab' hab' => ?_)).1 h0 ab (by simpa using ⟨h1, h2⟩)
  simp only [mem_filter, mem_univ, true_and] at hab'
  exact x_nn hf _ _ i (le_trans hab'.1 hab'.2)

lemma other_strip (hf : Feasible p v) {i i' : Fin p.N} (hne : i ≠ i') :
    ∃ ab ∈ Str p, v.x ab.1 ab.2 i = 1 ∧ v.x ab.1 ab.2 i' = 0 := by
  obtain ⟨j, hj⟩ := hole_row hf i'
  obtain ⟨ab, hab, h1, h2, hx⟩ := cov_col hf i j (hole_col_ne hf hj hne)
  exact ⟨ab, hab, hx, cov_zero hf i' j hj ab h1 h2⟩

lemma mid (hf : Feasible p v) (r : ℕ) (hr : r + 1 < p.N) {a b : Fin p.N} (hab : a ≤ b) :
    v.x a b ⟨r + 1, hr⟩ - v.x a b ⟨r, by omega⟩ - v.s a b ⟨r + 1, hr⟩
      + v.t a b ⟨r, by omega⟩ = 0 :=
  hf.hmid a b ⟨r + 1, hr⟩ (by simp) hab

def An (v : Vars p) (n : ℕ) : ℤ :=
  if h : n < p.N then ∑ ab ∈ Str p, v.x ab.1 ab.2 ⟨n, h⟩ else 0

def Sn (v : Vars p) (n : ℕ) : ℤ :=
  if h : n < p.N then ∑ ab ∈ Str p, v.s ab.1 ab.2 ⟨n, h⟩ else 0

def Tn (v : Vars p) (n : ℕ) : ℤ :=
  if h : n < p.N then ∑ ab ∈ Str p, v.t ab.1 ab.2 ⟨n, h⟩ else 0

lemma An_eq {n : ℕ} (h : n < p.N) :
    An v n = ∑ ab ∈ Str p, v.x ab.1 ab.2 ⟨n, h⟩ := by simp [An, h]

lemma Sn_eq {n : ℕ} (h : n < p.N) :
    Sn v n = ∑ ab ∈ Str p, v.s ab.1 ab.2 ⟨n, h⟩ := by simp [Sn, h]

lemma Tn_eq {n : ℕ} (h : n < p.N) :
    Tn v n = ∑ ab ∈ Str p, v.t ab.1 ab.2 ⟨n, h⟩ := by simp [Tn, h]

lemma tele (hf : Feasible p v) : ∀ r, r < p.N →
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

lemma Sn_ge (hf : Feasible p v) (hN : 3 ≤ p.N) (k : ℕ) (hk : k < p.N) :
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

lemma Tn_ge (hf : Feasible p v) (k : ℕ) (hk : k + 1 < p.N) : 1 ≤ Tn v k := by
  rw [Tn_eq (by omega : k < p.N)]
  obtain ⟨ab, hab, h1, h0⟩ := other_strip hf (i := ⟨k, by omega⟩) (i' := ⟨k + 1, hk⟩)
    (by simp [Fin.ext_iff])
  have hm := mid hf k hk (strle hab)
  have hs := s_nn hf ab.1 ab.2 ⟨k + 1, hk⟩ (strle hab)
  calc (1 : ℤ) ≤ v.t ab.1 ab.2 ⟨k, by omega⟩ := by omega
    _ ≤ _ := single_le_sum (f := fun ab : Fin p.N × Fin p.N => v.t ab.1 ab.2 ⟨k, by omega⟩)
        (fun c hc => t_nn hf _ _ _ (strle hc)) hab

end

end EvoCut.Imo6.CutProof
