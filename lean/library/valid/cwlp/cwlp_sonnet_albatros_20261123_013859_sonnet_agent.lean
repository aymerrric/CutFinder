/- LIBRARY LABELS
name:       cwlp_sonnet_albatros_20261123_013859_sonnet_agent
claim:      valid
problem:    cwlp
python:     cwlp_sonnet_albatros_20261123_013859_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Hybrid of the two parents. The structure comes from Parent 2: prefix rows over customers sorted by decreasing demand, where the prefix is the longest one in which any k members exceed u[j]. Those rows are used for k=2, 3 and also k=4. The k=4 row is new and allows at most 3 customers per open warehouse. The numeric thresholds come from Parent 1: the quarter-size packing idea, the x≤y links on the ...
families:   strong linking; customers per warehouse; minimum number of warehouses; total capacity covers demand
labels:     strong linking x <= y on two cheapest warehouses; capacity-based cardinality cover on fitting customers; prefix cover inequalities on demand-sorted customers (k=2,3,4); aggregate capacity cover: total demand <= sum u_j y_j; minimum number of open facilities (largest capacities cover total demand)
techniques: y_j = 0 forces every x_ij = 0 via capacity constraint and positive demands; sum of binaries equals the cardinality of the set of ones, bounded by c*y_j via case split on y_j; rank by (key, index) is a bijection onto 0..n-1 and the rank<b set has exactly b elements; exchange argument: any k customers in a prefix have total demand at least the window sum of k consecutive sorted demands; k assigned customers in a prefix whose window exceeds capacity violate capacity, so at most k-1 are assigned; the n smallest demands are the cheapest n-subset, so S.card assigned customers fit implies S.card <= njCount; summing demand-weighted assignment over customers and warehouses gives total demand <= sum u_j y_j; open set O covers demand, so the |O| largest capacities do too, hence |O| >= minOpen via sInf
summary:    The cut bundles strong linking x_ij <= y_j for the two cheapest warehouses, per-warehouse cardinality and prefix-cover inequalities (at most njCount, 1, 2 or 3 customers from a fitting set or demand-sorted prefix), the aggregate capacity cover, and a lower bound on the number of open warehouses. The proof splits on y_j in {0,1}, uses rank/exchange arguments to compare any set of assigned customers with sorted windows or smallest-demand prefixes against capacity, and for the open-facility bound compares the open set with the largest-capacity set of equal size.
lines:      381 (proof part 312)
prover:     sonnet agent   source: cwlp_sonnet_albatros_20261123_013859_sonnet_agent   added: 2026-11-30
lemmas:
  def firstTwo (p : Params) (i : Fin p.nI) (j : Fin p.nJ) : Prop
  lemma rk_lt {n : ℕ} (g : Fin n → ℝ) (rk : Fin n → ℕ)
  lemma rk_lt_n {n : ℕ} (g : Fin n → ℝ) (rk : Fin n → ℕ)
  lemma rk_inj {n : ℕ} (g : Fin n → ℝ) (rk : Fin n → ℕ)
  lemma rk_surj {n : ℕ} (g : Fin n → ℝ) (rk : Fin n → ℕ)
  lemma card_rk_lt {n : ℕ} (g : Fin n → ℝ) (rk : Fin n → ℕ)
  lemma le_of_rk_lt {n : ℕ} (g : Fin n → ℝ) (rk : Fin n → ℕ)
  lemma sum_ge {α : Type*} [DecidableEq α] (S W : Finset α) (d : α → ℝ)
  lemma sum_le_of {α : Type*} [DecidableEq α] (S W : Finset α) (d : α → ℝ)
  lemma x_zero {p : Params} {v : Vars p} (h : Feasible p v) (j : Fin p.nJ)
  lemma sum_d_le {p : Params} {v : Vars p} (h : Feasible p v) (j : Fin p.nJ)
  lemma sum_x_le {p : Params} {v : Vars p} (h : Feasible p v) (j : Fin p.nJ)
  lemma cover_le {p : Params} {v : Vars p} (h : Feasible p v)
  lemma prefLen_spec (p : Params) (k : ℕ) (cap : ℝ) (hk : 1 ≤ k)
  lemma window_le (p : Params) (k m : ℕ) (hkm : k ≤ m) (hm : m ≤ p.nI)
  lemma prefix_le {p : Params} {v : Vars p} (h : Feasible p v) (j : Fin p.nJ) (k : ℕ)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Cwlp

open BigOperators Finset

namespace EvoCut.Cwlp.CutProof

open Classical

/-- Rank of customer i when sorted by decreasing demand (ties by index). -/
noncomputable def rankDem (p : Params) (i : Fin p.nI) : ℕ :=
  (Finset.univ.filter (fun i' : Fin p.nI => p.d i < p.d i' ∨ (p.d i' = p.d i ∧ i' < i))).card

/-- Rank of customer i when sorted by increasing demand (ties by index). -/
noncomputable def rankAsc (p : Params) (i : Fin p.nI) : ℕ :=
  (Finset.univ.filter (fun i' : Fin p.nI => p.d i' < p.d i ∨ (p.d i' = p.d i ∧ i' < i))).card

/-- Rank of warehouse j when sorted by decreasing capacity (ties by index). -/
noncomputable def rankCap (p : Params) (j : Fin p.nJ) : ℕ :=
  (Finset.univ.filter (fun j' : Fin p.nJ => p.u j < p.u j' ∨ (p.u j' = p.u j ∧ j' < j))).card

/-- Warehouse j is among the 2 cheapest for customer i (stable sort by c). -/
def firstTwo (p : Params) (i : Fin p.nI) (j : Fin p.nJ) : Prop :=
  (Finset.univ.filter (fun j' : Fin p.nJ => p.c i j' < p.c i j ∨ (p.c i j' = p.c i j ∧ j' < j))).card < 2

/-- Sum of demands of the sorted-by-decreasing-demand positions t-k .. t-1 (P[t]-P[t-k]). -/
noncomputable def window (p : Params) (k t : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => t - k ≤ rankDem p i ∧ rankDem p i < t), p.d i

/-- Python `prefix_len(k, cap)`: the last t such that all windows of size k ending at k..t exceed cap. -/
noncomputable def prefLen (p : Params) (k : ℕ) (cap : ℝ) : ℕ :=
  ((Finset.range (p.nI + 1)).filter
    (fun t => k ≤ t ∧ ∀ t', k ≤ t' → t' ≤ t → cap < window p k t')).sup id

/-- Python `nj`: number of smallest demands that fit greedily in capacity of warehouse j. -/
noncomputable def njCount (p : Params) (j : Fin p.nJ) : ℕ :=
  ((Finset.range (p.nI + 1)).filter
    (fun n => (∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => rankAsc p i < n), p.d i) ≤ p.u j)).sup id

/-- Python `fit`: customers whose demand fits in warehouse j. -/
noncomputable def fitSet (p : Params) (j : Fin p.nJ) : Finset (Fin p.nI) :=
  Finset.univ.filter (fun i : Fin p.nI => p.d i ≤ p.u j)

/-- Python `p`: number of largest capacities needed to cover total demand. -/
noncomputable def minOpen (p : Params) : ℕ :=
  if ∃ n : ℕ, n ≤ p.nJ ∧ (∑ i : Fin p.nI, p.d i) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => rankCap p j < n), p.u j then
    sInf {n : ℕ | n ≤ p.nJ ∧ (∑ i : Fin p.nI, p.d i) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => rankCap p j < n), p.u j}
  else p.nJ

/-- The cut: all constraints added by the Python code. -/
noncomputable def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ (i : Fin p.nI) (j : Fin p.nJ), firstTwo p i j → v.x i j ≤ v.y j) ∧
  (∀ j : Fin p.nJ,
    (njCount p j < (fitSet p j).card →
      ∑ i ∈ fitSet p j, (v.x i j : ℝ) ≤ (njCount p j : ℝ) * (v.y j : ℝ)) ∧
    (2 ≤ prefLen p 2 (p.u j) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => rankDem p i < prefLen p 2 (p.u j)), (v.x i j : ℝ)
        ≤ (v.y j : ℝ)) ∧
    (3 ≤ prefLen p 3 (p.u j) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => rankDem p i < prefLen p 3 (p.u j)), (v.x i j : ℝ)
        ≤ 2 * (v.y j : ℝ)) ∧
    (4 ≤ prefLen p 4 (p.u j) ∧ prefLen p 3 (p.u j) < prefLen p 4 (p.u j) ∧ 3 < njCount p j →
      ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => rankDem p i < prefLen p 4 (p.u j)), (v.x i j : ℝ)
        ≤ 3 * (v.y j : ℝ))) ∧
  ((∑ i : Fin p.nI, p.d i) ≤ ∑ j : Fin p.nJ, p.u j * (v.y j : ℝ)) ∧
  ((minOpen p : ℝ) ≤ ∑ j : Fin p.nJ, (v.y j : ℝ))

/-! ### Generic rank facts (lexicographic order on a real key, ties broken by index) -/

private lemma rk_lt {n : ℕ} (g : Fin n → ℝ) (rk : Fin n → ℕ)
    (hrk : ∀ a, rk a = (Finset.univ.filter
      (fun b : Fin n => g b < g a ∨ (g b = g a ∧ b < a))).card)
    {a b : Fin n} (h : g a < g b ∨ (g a = g b ∧ a < b)) : rk a < rk b := by
  rw [hrk a, hrk b]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨a, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
    · simp
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rcases hc with hc | ⟨hc1, hc2⟩ <;> rcases h with h | ⟨h1, h2⟩
    · left; linarith
    · left; linarith
    · left; linarith
    · right; exact ⟨by linarith, lt_trans hc2 h2⟩

private lemma rk_lt_n {n : ℕ} (g : Fin n → ℝ) (rk : Fin n → ℕ)
    (hrk : ∀ a, rk a = (Finset.univ.filter
      (fun b : Fin n => g b < g a ∨ (g b = g a ∧ b < a))).card) (a : Fin n) : rk a < n := by
  rw [hrk a]
  calc _ < (Finset.univ : Finset (Fin n)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
        exact ⟨a, Finset.mem_univ _, by simp⟩
    _ = n := by simp

private lemma rk_inj {n : ℕ} (g : Fin n → ℝ) (rk : Fin n → ℕ)
    (hrk : ∀ a, rk a = (Finset.univ.filter
      (fun b : Fin n => g b < g a ∨ (g b = g a ∧ b < a))).card) : Function.Injective rk := by
  intro a b hab
  by_contra hne
  rcases lt_trichotomy (g a) (g b) with h | h | h
  · have := rk_lt g rk hrk (Or.inl h); omega
  · rcases lt_or_gt_of_ne hne with h' | h'
    · have := rk_lt g rk hrk (Or.inr ⟨h, h'⟩); omega
    · have := rk_lt g rk hrk (a := b) (b := a) (Or.inr ⟨h.symm, h'⟩); omega
  · have := rk_lt g rk hrk (a := b) (b := a) (Or.inl h); omega

private lemma rk_surj {n : ℕ} (g : Fin n → ℝ) (rk : Fin n → ℕ)
    (hrk : ∀ a, rk a = (Finset.univ.filter
      (fun b : Fin n => g b < g a ∨ (g b = g a ∧ b < a))).card) (r : ℕ) (hr : r < n) :
    ∃ a, rk a = r := by
  have hf : Function.Injective (fun a : Fin n => (⟨rk a, rk_lt_n g rk hrk a⟩ : Fin n)) := by
    intro a b hab
    exact rk_inj g rk hrk (by simpa using hab)
  obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.1 hf) ⟨r, hr⟩
  exact ⟨a, by simpa using congrArg Fin.val ha⟩

private lemma card_rk_lt {n : ℕ} (g : Fin n → ℝ) (rk : Fin n → ℕ)
    (hrk : ∀ a, rk a = (Finset.univ.filter
      (fun b : Fin n => g b < g a ∨ (g b = g a ∧ b < a))).card) {b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter (fun a : Fin n => rk a < b)).card = b := by
  have himg : (Finset.univ.filter (fun a : Fin n => rk a < b)).image rk = Finset.range b := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hr
      obtain ⟨a, ha⟩ := rk_surj g rk hrk r (by omega)
      exact ⟨a, by omega, ha⟩
  rw [← Finset.card_image_of_injective _ (rk_inj g rk hrk), himg, Finset.card_range]

private lemma le_of_rk_lt {n : ℕ} (g : Fin n → ℝ) (rk : Fin n → ℕ)
    (hrk : ∀ a, rk a = (Finset.univ.filter
      (fun b : Fin n => g b < g a ∨ (g b = g a ∧ b < a))).card) {a b : Fin n}
    (h : rk a < rk b) : g a ≤ g b := by
  by_contra hc
  push_neg at hc
  have := rk_lt g rk hrk (a := b) (b := a) (Or.inl hc)
  omega

/-- Exchange argument: a set `W` of the same size whose elements are all at most (in `d`) the
elements of `S` outside `W` has the smaller sum. -/
private lemma sum_ge {α : Type*} [DecidableEq α] (S W : Finset α) (d : α → ℝ)
    (hcard : S.card = W.card) (hcmp : ∀ s ∈ S, s ∉ W → ∀ w ∈ W, d w ≤ d s) :
    ∑ w ∈ W, d w ≤ ∑ s ∈ S, d s := by
  have h1 : ∑ s ∈ S \ W, d s + ∑ s ∈ S ∩ W, d s = ∑ s ∈ S, d s := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S W), Finset.sdiff_union_inter]
  have h2 : ∑ s ∈ W \ S, d s + ∑ s ∈ W ∩ S, d s = ∑ s ∈ W, d s := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter W S), Finset.sdiff_union_inter]
  rw [Finset.inter_comm] at h2
  have hc : (S \ W).card = (W \ S).card := by
    have a := Finset.card_sdiff_add_card_inter S W
    have b := Finset.card_sdiff_add_card_inter W S
    rw [Finset.inter_comm] at b
    omega
  rcases (S \ W).eq_empty_or_nonempty with he | hne
  · have : W \ S = ∅ := by
      rw [← Finset.card_eq_zero, ← hc, he]; rfl
    rw [he] at h1
    rw [this] at h2
    simp only [Finset.sum_empty] at h1 h2
    linarith
  · obtain ⟨s0, hs0, hmin⟩ := Finset.exists_min_image (S \ W) d hne
    have hA : (S \ W).card • d s0 ≤ ∑ s ∈ S \ W, d s :=
      Finset.card_nsmul_le_sum _ _ _ hmin
    have hs0' := Finset.mem_sdiff.1 hs0
    have hB : ∑ s ∈ W \ S, d s ≤ (W \ S).card • d s0 :=
      Finset.sum_le_card_nsmul _ _ _ (fun w hw =>
        hcmp s0 hs0'.1 hs0'.2 w (Finset.mem_sdiff.1 hw).1)
    rw [← hc] at hB
    linarith

private lemma sum_le_of {α : Type*} [DecidableEq α] (S W : Finset α) (d : α → ℝ)
    (hcard : S.card = W.card) (hcmp : ∀ s ∈ S, s ∉ W → ∀ w ∈ W, d s ≤ d w) :
    ∑ s ∈ S, d s ≤ ∑ w ∈ W, d w := by
  have := sum_ge S W (fun i => - d i) hcard (fun s hs hsW w hw => neg_le_neg (hcmp s hs hsW w hw))
  simp only [Finset.sum_neg_distrib] at this
  linarith

/-! ### Feasible points -/

private lemma x_zero {p : Params} {v : Vars p} (h : Feasible p v) (j : Fin p.nJ)
    (hy : v.y j = 0) (i : Fin p.nI) : v.x i j = 0 := by
  have hc := h.hcap j
  rw [hy] at hc
  have hle : p.d i * (v.x i j : ℝ) ≤ ∑ i', p.d i' * (v.x i' j : ℝ) :=
    Finset.single_le_sum (f := fun i' => p.d i' * (v.x i' j : ℝ)) (fun i' _ => by
      have := p.hd_pos i'
      rcases h.hx_bin i' j with e | e <;> simp [e, this.le]) (Finset.mem_univ i)
  rcases h.hx_bin i j with e | e
  · exact e
  · rw [e] at hle
    have := p.hd_pos i
    simp at hc hle
    linarith

private lemma sum_d_le {p : Params} {v : Vars p} (h : Feasible p v) (j : Fin p.nJ)
    (hy : v.y j = 1) (S : Finset (Fin p.nI)) (hS : ∀ i ∈ S, v.x i j = 1) :
    ∑ i ∈ S, p.d i ≤ p.u j := by
  have hc := h.hcap j
  rw [hy] at hc
  calc ∑ i ∈ S, p.d i = ∑ i ∈ S, p.d i * (v.x i j : ℝ) :=
        Finset.sum_congr rfl (fun i hi => by rw [hS i hi]; simp)
    _ ≤ ∑ i, p.d i * (v.x i j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by
          have := p.hd_pos i
          rcases h.hx_bin i j with e | e <;> simp [e, this.le])
    _ ≤ p.u j * ((1 : ℤ) : ℝ) := hc
    _ = p.u j := by simp

private lemma sum_x_le {p : Params} {v : Vars p} (h : Feasible p v) (j : Fin p.nJ)
    (F : Finset (Fin p.nI)) (c : ℕ)
    (H : v.y j = 1 → ∀ S ⊆ F, (∀ i ∈ S, v.x i j = 1) → S.card ≤ c) :
    ∑ i ∈ F, (v.x i j : ℝ) ≤ (c : ℝ) * (v.y j : ℝ) := by
  rcases h.hy_bin j with hy | hy
  · have : ∀ i ∈ F, (v.x i j : ℝ) = 0 := fun i _ => by rw [x_zero h j hy i]; simp
    rw [Finset.sum_eq_zero this, hy]; simp
  · have hsum : ∑ i ∈ F, (v.x i j : ℝ) = ((F.filter (fun i => v.x i j = 1)).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      exact Finset.sum_congr rfl (fun i _ => by rcases h.hx_bin i j with e | e <;> simp [e])
    have := H hy (F.filter (fun i => v.x i j = 1)) (Finset.filter_subset _ _)
      (fun i hi => (Finset.mem_filter.1 hi).2)
    rw [hsum, hy]
    simp only [Int.cast_one, mul_one]
    exact_mod_cast this

private lemma cover_le {p : Params} {v : Vars p} (h : Feasible p v) :
    (∑ i : Fin p.nI, p.d i) ≤ ∑ j : Fin p.nJ, p.u j * (v.y j : ℝ) := by
  have : ∑ i, p.d i = ∑ i, ∑ j, p.d i * (v.x i j : ℝ) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum]
    have : ∑ j, (v.x i j : ℝ) = 1 := by exact_mod_cast h.hassign i
    rw [this, mul_one]
  rw [this, Finset.sum_comm]
  exact Finset.sum_le_sum (fun j _ => h.hcap j)

/-! ### Prefix rows -/

private lemma prefLen_spec (p : Params) (k : ℕ) (cap : ℝ) (hk : 1 ≤ k)
    (h : k ≤ prefLen p k cap) :
    k ≤ prefLen p k cap ∧ prefLen p k cap ≤ p.nI ∧ cap < window p k (prefLen p k cap) := by
  set s := (Finset.range (p.nI + 1)).filter
    (fun t => k ≤ t ∧ ∀ t', k ≤ t' → t' ≤ t → cap < window p k t') with hs
  have hP : prefLen p k cap = s.sup id := rfl
  have hne : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with he | hne
    · rw [hP, he] at h
      simp at h
      omega
    · exact hne
  obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup s hne id
  rw [hP, hsup]
  rw [hs, Finset.mem_filter, Finset.mem_range] at ha
  exact ⟨ha.2.1, by simp only [id]; omega, ha.2.2 a ha.2.1 le_rfl⟩

private lemma window_le (p : Params) (k m : ℕ) (hkm : k ≤ m) (hm : m ≤ p.nI)
    (S : Finset (Fin p.nI)) (hS : ∀ i ∈ S, rankDem p i < m) (hcard : S.card = k) :
    window p k m ≤ ∑ i ∈ S, p.d i := by
  have hrk : ∀ a, rankDem p a = (Finset.univ.filter
      (fun b : Fin p.nI => (fun i => - p.d i) b < (fun i => - p.d i) a ∨
        ((fun i => - p.d i) b = (fun i => - p.d i) a ∧ b < a))).card := by
    intro a
    simp only [rankDem, neg_lt_neg_iff, neg_inj]
  have h1 := card_rk_lt _ _ hrk hm
  have h2 := card_rk_lt _ _ hrk (b := m - k) (by omega)
  have hsub : (Finset.univ.filter (fun i : Fin p.nI => rankDem p i < m - k)) ⊆
      (Finset.univ.filter (fun i : Fin p.nI => rankDem p i < m)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hW : (Finset.univ.filter
      (fun i : Fin p.nI => m - k ≤ rankDem p i ∧ rankDem p i < m)).card = k := by
    have : (Finset.univ.filter (fun i : Fin p.nI => m - k ≤ rankDem p i ∧ rankDem p i < m)) =
        (Finset.univ.filter (fun i : Fin p.nI => rankDem p i < m)) \
          (Finset.univ.filter (fun i : Fin p.nI => rankDem p i < m - k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      omega
    rw [this, Finset.card_sdiff_of_subset hsub, h1, h2]
    omega
  unfold window
  refine sum_ge S _ p.d (by rw [hcard, hW]) (fun s hs hsW w hw => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsW hw
  have hsm := hS s hs
  have : rankDem p s < rankDem p w := by omega
  have := le_of_rk_lt _ _ hrk this
  simp only [neg_le_neg_iff] at this
  exact this

private lemma prefix_le {p : Params} {v : Vars p} (h : Feasible p v) (j : Fin p.nJ) (k : ℕ)
    (hk : 1 ≤ k) (hm : k ≤ prefLen p k (p.u j)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => rankDem p i < prefLen p k (p.u j)),
        (v.x i j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (v.y j : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := prefLen_spec p k (p.u j) hk hm
  apply sum_x_le h j _ (k - 1)
  intro hy S hSsub hSx
  by_contra hlt
  push_neg at hlt
  obtain ⟨S', hS', hc⟩ := Finset.exists_subset_card_eq (show k ≤ S.card by omega)
  have a := window_le p k _ h1 h2 S' (fun i hi => by
    have := hSsub (hS' hi)
    simpa using this) hc
  have b := sum_d_le h j hy S' (fun i hi => hSx i (hS' hi))
  linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have h : Feasible p v := h
  refine ⟨?_, ?_, cover_le h, ?_⟩
  · intro i j _
    rcases h.hy_bin j with hy | hy
    · rw [x_zero h j hy i, hy]
    · rcases h.hx_bin i j with e | e <;> omega
  · intro j
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _
      apply sum_x_le h j _ (njCount p j)
      intro hy S _ hSx
      have hn : S.card ≤ p.nI := by simpa using Finset.card_le_univ S
      have hsum := sum_d_le h j hy S hSx
      have hrk : ∀ a, rankAsc p a = (Finset.univ.filter
          (fun b : Fin p.nI => p.d b < p.d a ∨ (p.d b = p.d a ∧ b < a))).card := fun a => rfl
      have hW := card_rk_lt _ _ hrk hn
      have hge := sum_ge S (Finset.univ.filter (fun i : Fin p.nI => rankAsc p i < S.card)) p.d
        (by rw [hW]) (fun s _ hsW w hw => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsW hw
          exact le_of_rk_lt _ _ hrk (by omega))
      have hmem : S.card ∈ (Finset.range (p.nI + 1)).filter
          (fun n => (∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => rankAsc p i < n), p.d i)
            ≤ p.u j) :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), le_trans hge hsum⟩
      exact Finset.le_sup (f := id) hmem
    · intro h2
      have := prefix_le h j 2 (by norm_num) h2
      simpa using this
    · intro h3
      have := prefix_le h j 3 (by norm_num) h3
      simpa using this
    · rintro ⟨h4, _, _⟩
      have := prefix_le h j 4 (by norm_num) h4
      norm_num at this
      exact this
  · -- minimum number of open warehouses
    set O := Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1) with hO
    have hY : ∑ j, (v.y j : ℝ) = O.card := by
      rw [hO, Finset.card_filter]
      push_cast
      exact Finset.sum_congr rfl (fun j _ => by rcases h.hy_bin j with e | e <;> simp [e])
    have hU : ∑ j, p.u j * (v.y j : ℝ) = ∑ j ∈ O, p.u j := by
      rw [hO, Finset.sum_filter]
      exact Finset.sum_congr rfl (fun j _ => by rcases h.hy_bin j with e | e <;> simp [e])
    have hN : O.card ≤ p.nJ := by simpa using Finset.card_le_univ O
    have hrk : ∀ a, rankCap p a = (Finset.univ.filter
        (fun b : Fin p.nJ => (fun j => - p.u j) b < (fun j => - p.u j) a ∨
          ((fun j => - p.u j) b = (fun j => - p.u j) a ∧ b < a))).card := by
      intro a
      simp only [rankCap, neg_lt_neg_iff, neg_inj]
    have hW := card_rk_lt _ _ hrk hN
    have hge := sum_le_of O (Finset.univ.filter (fun j : Fin p.nJ => rankCap p j < O.card)) p.u
      (by rw [hW]) (fun s _ hsW w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsW hw
        have := le_of_rk_lt _ _ hrk (show rankCap p w < rankCap p s by omega)
        simpa using this)
    have hcov := cover_le h
    rw [hU] at hcov
    have hex : ∃ n : ℕ, n ≤ p.nJ ∧ (∑ i : Fin p.nI, p.d i) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => rankCap p j < n), p.u j :=
      ⟨O.card, hN, by linarith⟩
    unfold minOpen
    rw [if_pos hex]
    have hle := Nat.sInf_le (s := {n : ℕ | n ≤ p.nJ ∧ (∑ i : Fin p.nI, p.d i) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => rankCap p j < n), p.u j})
      (m := O.card) ⟨hN, by linarith⟩
    rw [hY]
    exact_mod_cast hle
