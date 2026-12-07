/- LIBRARY LABELS
name:       paper_sage_muse
claim:      valid
problem:    cwlp
python:     paper_sage_muse.py   (the cut's Python code and idea, next to this file)
idea:       (see the comments of the code)
families:   total capacity covers demand; slot cover; strong linking; fixing x = 0; conflict clique
labels:     aggregate capacity cover (total capacity >= total demand); slot-count cover with floor(u_j/w) slots (SAGE-style); strong linking x_ij <= y_j; capacity-based variable fixing x_ij = 0 when d_i > u_j; greedy conflict clique inequality sum x_ij <= y_j; big-customer cardinality cover sum x_ij <= 2 y_j
techniques: summing capacity constraints over warehouses and swapping sums with single-assignment gives total capacity >= total demand; a customer with demand w or more consumes at least w of capacity, so at most floor(u_j/w) such customers fit in an open warehouse; closed warehouse (y_j = 0) forces all assigned demand to be zero via positive demands; integer floor argument: integral count <= u_j/w implies count <= floor(u_j/w); summing per-warehouse slot bounds over j and using each customer assigned exactly once gives slotCount <= sum floor(u_j/w) y_j; single term of a nonnegative sum is at most the sum, so assigned customer's demand <= u_j y_j; demand-order precedence is a strict total order and rank is strictly monotone and injective; greedy clique membership at the final stage implies the stage-s condition (pairwise demand sum exceeds capacity, or demand above u_j/2), so no two clique members share an open warehouse
summary:    The cut bundles an aggregate capacity bound, floor-slot cover inequalities for the top distinct demand values, strong linking and oversize fixing, a greedy pairwise-conflict clique bound sum x <= y, and a bound of 2y over customers with demand above a third of capacity. The proof derives each from the knapsack capacity constraint, assignment equalities and binarity, using single-term and subset-sum bounds, floor integrality, and rank/monotonicity lemmas about the demand ordering to analyze the greedy clique construction.
lines:      595 (proof part 550)
prover:     muse-spark-1.3-contributor loop   source: paper_sage_muse   added: 2026-11-30
lemmas:
  def ByDemandPrecedes (p : Params) (k i : Fin p.nI) : Prop
  def IsSageV (p : Params) (w : ℝ) : Prop
  lemma x_cast_nonneg (p : Params) (v : Vars p) (h : Feasible p v)
  lemma y_cast_nonneg (p : Params) (v : Vars p) (h : Feasible p v)
  lemma y_cast_le_one (p : Params) (v : Vars p) (h : Feasible p v)
  lemma term_nonneg (p : Params) (v : Vars p) (h : Feasible p v)
  lemma hass_real (p : Params) (v : Vars p) (h : Feasible p v)
  lemma link_le (p : Params) (v : Vars p) (h : Feasible p v)
  lemma too_big_le (p : Params) (v : Vars p) (h : Feasible p v)
  lemma cap_global (p : Params) (v : Vars p) (h : Feasible p v)
  lemma slots_global (p : Params) (v : Vars p) (h : Feasible p v)
  lemma precedes_irrefl (p : Params) (i : Fin p.nI)
  lemma precedes_trans (p : Params) (a b c : Fin p.nI)
  lemma precedes_trichotomy (p : Params) (a b : Fin p.nI) (hne : a ≠ b)
  lemma rank_lt (p : Params) (i : Fin p.nI) : demandRank p i < p.nI
  lemma rank_lt_of_precedes (p : Params) (k i : Fin p.nI)
  lemma rank_ne_of_ne (p : Params) (a b : Fin p.nI) (hne : a ≠ b)
  lemma demand_ge_of_rank_lt (p : Params) (a b : Fin p.nI)
  lemma clique_step (p : Params) (j : Fin p.nJ) (t : ℕ) (i : Fin p.nI)
  lemma clique_pred_of_succ (p : Params) (j : Fin p.nJ) (t : ℕ) (i : Fin p.nI)
  lemma clique_mono (p : Params) (j : Fin p.nJ) {t1 t2 : ℕ} (hle : t1 ≤ t2)
  lemma clique_rank_lt (p : Params) (j : Fin p.nJ) (t : ℕ)
  lemma clique_stable_le (p : Params) (j : Fin p.nJ) (i : Fin p.nI) (s : ℕ)
  lemma clique_condition (p : Params) (j : Fin p.nJ) (i : Fin p.nI) (s : ℕ)
  lemma clique_pairwise (p : Params) (j : Fin p.nJ) (a b : Fin p.nI)
  lemma mem_clique_iff (p : Params) (j : Fin p.nJ) (i : Fin p.nI)
  lemma mem_big_iff (p : Params) (j : Fin p.nJ) (i : Fin p.nI)
  lemma sum_eq_filter_card (p : Params) (v : Vars p) (h : Feasible p v)
  lemma exists_two_of_sum_gt_one (p : Params) (v : Vars p) (h : Feasible p v)
  lemma clique_sum_le (p : Params) (v : Vars p) (h : Feasible p v)
  lemma big_sum_le (p : Params) (v : Vars p) (h : Feasible p v)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Cwlp

open BigOperators Finset

namespace EvoCut.Cwlp.CutProof

/-- Precedence in decreasing-demand order with index tie-break. -/
def ByDemandPrecedes (p : Params) (k i : Fin p.nI) : Prop :=
  p.d k > p.d i ∨ (p.d k = p.d i ∧ k.val < i.val)
/-- Rank in decreasing-demand order as number of predecessors. -/
noncomputable def demandRank (p : Params) (i : Fin p.nI) : ℕ := by
  classical
  exact (Finset.univ.filter (fun k : Fin p.nI => ByDemandPrecedes p k i)).card
/-- Greedy clique construction after processing ranks below t. -/
noncomputable def InCliqueUpTo (p : Params) (j : Fin p.nJ) : ℕ → Fin p.nI → Prop
  | 0, _ => False
  | t + 1, i => InCliqueUpTo p j t i ∨ (demandRank p i = t ∧ ¬ InCliqueUpTo p j t i ∧ (p.u j / 2 < p.d i ∨ ∀ k : Fin p.nI, InCliqueUpTo p j t k → p.d i + p.d k > p.u j))
/-- Membership in the final greedy clique. -/
noncomputable def InClique (p : Params) (j : Fin p.nJ) (i : Fin p.nI) : Prop :=
  InCliqueUpTo p j p.nI i
/-- Greedy clique set for a warehouse. -/
noncomputable def cliqueFinset (p : Params) (j : Fin p.nJ) : Finset (Fin p.nI) := by
  classical
  exact Finset.univ.filter (fun i : Fin p.nI => InClique p j i)
/-- Customers with demand exceeding a third of capacity. -/
noncomputable def bigFinset (p : Params) (j : Fin p.nJ) : Finset (Fin p.nI) := by
  classical
  exact Finset.univ.filter (fun i : Fin p.nI => p.u j / 3 < p.d i)
/-- Count of customers with demand at least w. -/
noncomputable def slotCount (p : Params) (w : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i)).card
/-- Demand among the eight largest distinct demand values. -/
def IsSageV (p : Params) (w : ℝ) : Prop :=
  (∃ i : Fin p.nI, p.d i = w) ∧ ¬ ∃ f : Fin 8 → Fin p.nI, (∀ a b : Fin 8, a < b → p.d (f a) < p.d (f b)) ∧ ∀ k : Fin 8, w < p.d (f k)
/-- SAGE-CWLP cut family. -/
noncomputable def Cut (p : Params) (v : Vars p) : Prop :=
  (Finset.sum Finset.univ (fun j : Fin p.nJ => p.u j * (v.y j : ℝ)) ≥ Finset.sum Finset.univ (fun i : Fin p.nI => p.d i)) ∧
  (∀ w : ℝ, IsSageV p w → ∃ kf : Fin p.nJ → ℤ, (∀ j : Fin p.nJ, (kf j : ℝ) ≤ p.u j / w ∧ p.u j / w < (kf j : ℝ) + 1) ∧ Finset.sum Finset.univ (fun j : Fin p.nJ => (kf j : ℝ) * (v.y j : ℝ)) ≥ (slotCount p w : ℝ)) ∧
  (∀ i : Fin p.nI, ∀ j : Fin p.nJ, v.x i j ≤ v.y j) ∧
  (∀ i : Fin p.nI, ∀ j : Fin p.nJ, p.u j < p.d i → v.x i j ≤ 0) ∧
  (∀ j : Fin p.nJ, 2 ≤ (cliqueFinset p j).card → Finset.sum (cliqueFinset p j) (fun i : Fin p.nI => (v.x i j : ℝ)) ≤ (v.y j : ℝ)) ∧
  (∀ j : Fin p.nJ, 3 ≤ (bigFinset p j).card → Finset.sum (bigFinset p j) (fun i : Fin p.nI => (v.x i j : ℝ)) ≤ 2 * (v.y j : ℝ))

private lemma x_cast_nonneg (p : Params) (v : Vars p) (h : Feasible p v)
    (i : Fin p.nI) (j : Fin p.nJ) : 0 ≤ (v.x i j : ℝ) := by
  rcases h.hx_bin i j with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma y_cast_nonneg (p : Params) (v : Vars p) (h : Feasible p v)
    (j : Fin p.nJ) : 0 ≤ (v.y j : ℝ) := by
  rcases h.hy_bin j with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma y_cast_le_one (p : Params) (v : Vars p) (h : Feasible p v)
    (j : Fin p.nJ) : (v.y j : ℝ) ≤ 1 := by
  rcases h.hy_bin j with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma term_nonneg (p : Params) (v : Vars p) (h : Feasible p v)
    (i : Fin p.nI) (j : Fin p.nJ) : 0 ≤ p.d i * (v.x i j : ℝ) :=
  mul_nonneg (le_of_lt (p.hd_pos i)) (x_cast_nonneg p v h i j)

private lemma hass_real (p : Params) (v : Vars p) (h : Feasible p v)
    (i : Fin p.nI) : ∑ j : Fin p.nJ, (v.x i j : ℝ) = 1 := by
  exact_mod_cast h.hassign i

private lemma link_le (p : Params) (v : Vars p) (h : Feasible p v)
    (i : Fin p.nI) (j : Fin p.nJ) : v.x i j ≤ v.y j := by
  rcases h.hx_bin i j with hx0 | hx1
  · rw [hx0]
    rcases h.hy_bin j with hy0 | hy1 <;> omega
  · rcases h.hy_bin j with hy0 | hy1
    · exfalso
      have e1 : (v.x i j : ℝ) = 1 := by rw [hx1]; norm_cast
      have e2 : p.u j * (v.y j : ℝ) = 0 := by rw [hy0]; simp
      have hsingle : p.d i * (v.x i j : ℝ) ≤ ∑ k : Fin p.nI, p.d k * (v.x k j : ℝ) :=
        Finset.single_le_sum (fun k _ => term_nonneg p v h k j) (Finset.mem_univ i)
      rw [e1, mul_one] at hsingle
      have hcap := h.hcap j
      rw [e2] at hcap
      have hd := p.hd_pos i
      linarith
    · rw [hx1, hy1]

private lemma too_big_le (p : Params) (v : Vars p) (h : Feasible p v)
    (i : Fin p.nI) (j : Fin p.nJ) (hlt : p.u j < p.d i) : v.x i j ≤ 0 := by
  rcases h.hx_bin i j with hx0 | hx1
  · omega
  · exfalso
    have e1 : (v.x i j : ℝ) = 1 := by rw [hx1]; norm_cast
    have hsingle : p.d i * (v.x i j : ℝ) ≤ ∑ k : Fin p.nI, p.d k * (v.x k j : ℝ) :=
      Finset.single_le_sum (fun k _ => term_nonneg p v h k j) (Finset.mem_univ i)
    rw [e1, mul_one] at hsingle
    have hcap := h.hcap j
    have hu := p.hu_nn j
    have hy_le : (v.y j : ℝ) ≤ 1 := y_cast_le_one p v h j
    have hub : p.u j * (v.y j : ℝ) ≤ p.u j := by
      have hle := mul_le_mul_of_nonneg_left hy_le hu
      simpa using hle
    linarith

private lemma cap_global (p : Params) (v : Vars p) (h : Feasible p v) :
    ∑ j : Fin p.nJ, p.u j * (v.y j : ℝ) ≥ ∑ i : Fin p.nI, p.d i := by
  have hsum : ∑ j : Fin p.nJ, (∑ i : Fin p.nI, p.d i * (v.x i j : ℝ))
      ≤ ∑ j : Fin p.nJ, p.u j * (v.y j : ℝ) :=
    Finset.sum_le_sum (fun j _ => h.hcap j)
  have heq : ∑ j : Fin p.nJ, (∑ i : Fin p.nI, p.d i * (v.x i j : ℝ))
      = ∑ i : Fin p.nI, p.d i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, hass_real p v h i, mul_one]
  linarith

private lemma slots_global (p : Params) (v : Vars p) (h : Feasible p v)
    (w : ℝ) (hw : IsSageV p w) :
    ∃ kf : Fin p.nJ → ℤ,
      (∀ j : Fin p.nJ, (kf j : ℝ) ≤ p.u j / w ∧ p.u j / w < (kf j : ℝ) + 1) ∧
      Finset.sum Finset.univ (fun j : Fin p.nJ => (kf j : ℝ) * (v.y j : ℝ))
        ≥ (slotCount p w : ℝ) := by
  obtain ⟨⟨i0, hi0⟩, _⟩ := hw
  have hw_pos : 0 < w := by rw [← hi0]; exact p.hd_pos i0
  refine ⟨fun j => Int.floor (p.u j / w),
    fun j => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩, ?_⟩
  classical
  have hW : ∀ j : Fin p.nJ,
      w * ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), (v.x i j : ℝ)
        ≤ p.u j * (v.y j : ℝ) := by
    intro j
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), w * (v.x i j : ℝ)
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), p.d i * (v.x i j : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact mul_le_mul_of_nonneg_right hi (x_cast_nonneg p v h i j)
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), p.d i * (v.x i j : ℝ)
        ≤ ∑ i : Fin p.nI, p.d i * (v.x i j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => term_nonneg p v h i j)
    have h3 := h.hcap j
    have hmul : w * ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), (v.x i j : ℝ)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), w * (v.x i j : ℝ) := by
      rw [Finset.mul_sum]
    linarith
  have hper : ∀ j : Fin p.nJ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), (v.x i j : ℝ)
        ≤ (Int.floor (p.u j / w) : ℝ) * (v.y j : ℝ) := by
    intro j
    rcases h.hy_bin j with hy0 | hy1
    · have hy0r : (v.y j : ℝ) = 0 := by simp [hy0]
      have hWj := hW j
      rw [hy0r, mul_zero] at hWj
      have hnn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), (v.x i j : ℝ) :=
        Finset.sum_nonneg (fun i _ => x_cast_nonneg p v h i j)
      have h0 : w * ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), (v.x i j : ℝ)
          ≤ w * 0 := by simpa using hWj
      have hle0 : ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), (v.x i j : ℝ) ≤ 0 :=
        le_of_mul_le_mul_left h0 hw_pos
      have hsum0 : ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), (v.x i j : ℝ) = 0 :=
        le_antisymm hle0 hnn
      rw [hsum0, hy0r, mul_zero]
    · have hy1r : (v.y j : ℝ) = 1 := by simp [hy1]
      have hWj := hW j
      rw [hy1r, mul_one] at hWj
      have hle_div : ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), (v.x i j : ℝ)
          ≤ p.u j / w := by
        rw [le_div_iff₀ hw_pos, mul_comm]
        exact hWj
      have hcast_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), (v.x i j : ℝ)
          = ((∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), v.x i j : ℤ) : ℝ) := by
        push_cast
        rfl
      have hInt_le : (∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), v.x i j : ℤ)
          ≤ Int.floor (p.u j / w) := by
        rw [Int.le_floor, ← hcast_eq]
        exact hle_div
      have hreal_le : ((∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), v.x i j : ℤ) : ℝ)
          ≤ (Int.floor (p.u j / w) : ℝ) := by exact_mod_cast hInt_le
      have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), (v.x i j : ℝ)
          ≤ (Int.floor (p.u j / w) : ℝ) := by rw [hcast_eq]; exact hreal_le
      rw [hy1r, mul_one]
      exact hsum_le
  have hswap : ∑ j : Fin p.nJ,
        ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), (v.x i j : ℝ)
      = ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i),
        ∑ j : Fin p.nJ, (v.x i j : ℝ) := Finset.sum_comm
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i),
        ∑ j : Fin p.nJ, (v.x i j : ℝ)
      = ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), (1 : ℝ) :=
    Finset.sum_congr rfl (fun i hi => hass_real p v h i)
  have hcount : ∑ j : Fin p.nJ,
        ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), (v.x i j : ℝ)
      = ((Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i)).card : ℝ) := by
    rw [hswap, h1]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hle : ∑ j : Fin p.nJ,
        ∑ i ∈ Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i), (v.x i j : ℝ)
      ≤ ∑ j : Fin p.nJ, (Int.floor (p.u j / w) : ℝ) * (v.y j : ℝ) :=
    Finset.sum_le_sum (fun j _ => hper j)
  rw [hcount] at hle
  have hnat : slotCount p w
      = (Finset.univ.filter (fun i : Fin p.nI => w ≤ p.d i)).card := rfl
  have hfinal : (slotCount p w : ℝ)
      ≤ ∑ j : Fin p.nJ, (Int.floor (p.u j / w) : ℝ) * (v.y j : ℝ) := by
    rw [hnat]
    exact hle
  exact hfinal

private lemma precedes_irrefl (p : Params) (i : Fin p.nI) :
    ¬ ByDemandPrecedes p i i := by
  simp [ByDemandPrecedes]

private lemma precedes_trans (p : Params) (a b c : Fin p.nI)
    (h1 : ByDemandPrecedes p a b) (h2 : ByDemandPrecedes p b c) :
    ByDemandPrecedes p a c := by
  unfold ByDemandPrecedes at h1 h2 ⊢
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · left; linarith
  · left; linarith
  · left; linarith
  · right
    exact ⟨by linarith, lt_trans l1 l2⟩

private lemma precedes_trichotomy (p : Params) (a b : Fin p.nI) (hne : a ≠ b) :
    ByDemandPrecedes p a b ∨ ByDemandPrecedes p b a := by
  unfold ByDemandPrecedes
  by_cases hlt : p.d a > p.d b
  · left; left; exact hlt
  · by_cases hgt : p.d b > p.d a
    · right; left; exact hgt
    · have heq : p.d a = p.d b :=
        le_antisymm (le_of_not_gt hlt) (le_of_not_gt hgt)
      have hval : a.val ≠ b.val := fun e => hne (Fin.ext e)
      have hvo := lt_or_gt_of_ne hval
      rcases hvo with hvo | hvo
      · left; right; exact ⟨heq, hvo⟩
      · right; right; exact ⟨heq.symm, hvo⟩

private lemma rank_lt (p : Params) (i : Fin p.nI) : demandRank p i < p.nI := by
  classical
  unfold demandRank
  have hsub : Finset.univ.filter (fun k : Fin p.nI => ByDemandPrecedes p k i)
      ⊆ (Finset.univ : Finset (Fin p.nI)) := Finset.subset_univ _
  have hne : Finset.univ.filter (fun k : Fin p.nI => ByDemandPrecedes p k i)
      ≠ (Finset.univ : Finset (Fin p.nI)) := by
    intro heq
    have hmem : i ∈ Finset.univ.filter (fun k : Fin p.nI => ByDemandPrecedes p k i) := by
      rw [heq]
      exact Finset.mem_univ i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact precedes_irrefl p i hmem
  have hss : Finset.univ.filter (fun k : Fin p.nI => ByDemandPrecedes p k i)
      ⊂ (Finset.univ : Finset (Fin p.nI)) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  have hlt := Finset.card_lt_card hss
  simpa [Finset.card_univ, Fintype.card_fin] using hlt

private lemma rank_lt_of_precedes (p : Params) (k i : Fin p.nI)
    (h : ByDemandPrecedes p k i) : demandRank p k < demandRank p i := by
  classical
  unfold demandRank
  have hsub : Finset.univ.filter (fun t : Fin p.nI => ByDemandPrecedes p t k)
      ⊆ Finset.univ.filter (fun t : Fin p.nI => ByDemandPrecedes p t i) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact precedes_trans p t k i ht h
  have hmem_i : k ∈ Finset.univ.filter (fun t : Fin p.nI => ByDemandPrecedes p t i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h
  have hmem_k : k ∉ Finset.univ.filter (fun t : Fin p.nI => ByDemandPrecedes p t k) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact precedes_irrefl p k
  have hne : Finset.univ.filter (fun t : Fin p.nI => ByDemandPrecedes p t k)
      ≠ Finset.univ.filter (fun t : Fin p.nI => ByDemandPrecedes p t i) := by
    intro heq
    rw [heq] at hmem_k
    exact hmem_k hmem_i
  have hss : Finset.univ.filter (fun t : Fin p.nI => ByDemandPrecedes p t k)
      ⊂ Finset.univ.filter (fun t : Fin p.nI => ByDemandPrecedes p t i) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  exact Finset.card_lt_card hss

private lemma rank_ne_of_ne (p : Params) (a b : Fin p.nI) (hne : a ≠ b) :
    demandRank p a ≠ demandRank p b := by
  rcases precedes_trichotomy p a b hne with h | h
  · have hlt := rank_lt_of_precedes p a b h
    omega
  · have hlt := rank_lt_of_precedes p b a h
    omega

private lemma demand_ge_of_rank_lt (p : Params) (a b : Fin p.nI)
    (h : demandRank p a < demandRank p b) : p.d b ≤ p.d a := by
  by_contra hcon
  push_neg at hcon
  have hprec : ByDemandPrecedes p b a := by
    unfold ByDemandPrecedes
    left
    exact hcon
  have hrank := rank_lt_of_precedes p b a hprec
  omega

private lemma clique_step (p : Params) (j : Fin p.nJ) (t : ℕ) (i : Fin p.nI)
    (h : InCliqueUpTo p j t i) : InCliqueUpTo p j (t + 1) i := by
  simp only [InCliqueUpTo]
  exact Or.inl h

private lemma clique_pred_of_succ (p : Params) (j : Fin p.nJ) (t : ℕ) (i : Fin p.nI)
    (hne : demandRank p i ≠ t) (h : InCliqueUpTo p j (t + 1) i) :
    InCliqueUpTo p j t i := by
  have hdisj : InCliqueUpTo p j t i ∨ (demandRank p i = t ∧ ¬ InCliqueUpTo p j t i ∧
      (p.u j / 2 < p.d i ∨ ∀ k : Fin p.nI, InCliqueUpTo p j t k → p.d i + p.d k > p.u j)) := by
    simpa only [InCliqueUpTo] using h
  rcases hdisj with hprev | ⟨heq, _, _⟩
  · exact hprev
  · exfalso; exact hne heq

private lemma clique_mono (p : Params) (j : Fin p.nJ) {t1 t2 : ℕ} (hle : t1 ≤ t2) :
    ∀ (i : Fin p.nI), InCliqueUpTo p j t1 i → InCliqueUpTo p j t2 i := by
  induction hle with
  | refl => intro i h; exact h
  | step _ ih => intro i h; exact clique_step p j _ i (ih i h)

private lemma clique_rank_lt (p : Params) (j : Fin p.nJ) (t : ℕ) :
    ∀ (i : Fin p.nI), InCliqueUpTo p j t i → demandRank p i < t := by
  induction t with
  | zero =>
    intro i h
    simp only [InCliqueUpTo] at h
  | succ t ih =>
    intro i h
    have hdisj : InCliqueUpTo p j t i ∨ (demandRank p i = t ∧ ¬ InCliqueUpTo p j t i ∧
        (p.u j / 2 < p.d i ∨ ∀ k : Fin p.nI, InCliqueUpTo p j t k → p.d i + p.d k > p.u j)) := by
      simpa only [InCliqueUpTo] using h
    rcases hdisj with hprev | ⟨heq, _, _⟩
    · have hlt := ih i hprev
      omega
    · omega

private lemma clique_stable_le (p : Params) (j : Fin p.nJ) (i : Fin p.nI) (s : ℕ)
    (hs : demandRank p i = s) (t : ℕ) :
    s + 1 ≤ t → InCliqueUpTo p j t i → InCliqueUpTo p j (s + 1) i := by
  induction t with
  | zero => intro hle _; omega
  | succ t ih =>
    intro hle h
    by_cases heq : t + 1 = s + 1
    · have hts : t = s := by omega
      subst hts
      exact h
    · have hne : demandRank p i ≠ t := by omega
      have hprev : InCliqueUpTo p j t i := clique_pred_of_succ p j t i hne h
      have hle' : s + 1 ≤ t := by omega
      exact ih hle' hprev

private lemma clique_condition (p : Params) (j : Fin p.nJ) (i : Fin p.nI) (s : ℕ)
    (hs : demandRank p i = s) (hfin : InClique p j i) :
    (p.u j / 2 < p.d i ∨ ∀ k : Fin p.nI, InCliqueUpTo p j s k → p.d i + p.d k > p.u j) := by
  have hfin' : InCliqueUpTo p j p.nI i := by
    unfold InClique at hfin
    exact hfin
  have hrank : demandRank p i < p.nI := rank_lt p i
  have hs_le : s + 1 ≤ p.nI := by omega
  have hmid : InCliqueUpTo p j (s + 1) i :=
    clique_stable_le p j i s hs p.nI hs_le hfin'
  have hdisj : InCliqueUpTo p j s i ∨ (demandRank p i = s ∧ ¬ InCliqueUpTo p j s i ∧
      (p.u j / 2 < p.d i ∨ ∀ k : Fin p.nI, InCliqueUpTo p j s k → p.d i + p.d k > p.u j)) := by
    simpa only [InCliqueUpTo] using hmid
  rcases hdisj with hprev | ⟨_, _, hcond⟩
  · exfalso
    have hr := clique_rank_lt p j s i hprev
    omega
  · exact hcond

private lemma clique_pairwise (p : Params) (j : Fin p.nJ) (a b : Fin p.nI)
    (ha : InClique p j a) (hb : InClique p j b) (hne : a ≠ b) :
    p.d a + p.d b > p.u j := by
  have hne_rank : demandRank p a ≠ demandRank p b := rank_ne_of_ne p a b hne
  have hlt : demandRank p a < demandRank p b ∨ demandRank p b < demandRank p a :=
    lt_or_gt_of_ne hne_rank
  rcases hlt with hlt | hlt
  · obtain ⟨s, hs⟩ : ∃ s, demandRank p b = s := ⟨_, rfl⟩
    have hcond := clique_condition p j b s hs hb
    obtain ⟨sa, hsa⟩ : ∃ sa, demandRank p a = sa := ⟨_, rfl⟩
    have hsa_le : sa + 1 ≤ p.nI := by
      have hr := rank_lt p a
      omega
    have ha_fin : InCliqueUpTo p j p.nI a := by
      unfold InClique at ha
      exact ha
    have ha_mid : InCliqueUpTo p j (sa + 1) a :=
      clique_stable_le p j a sa hsa p.nI hsa_le ha_fin
    have hle_sa_s : sa + 1 ≤ s := by omega
    have ha_up : InCliqueUpTo p j s a := clique_mono p j hle_sa_s a ha_mid
    rcases hcond with hbig | hall
    · have hge : p.d b ≤ p.d a := demand_ge_of_rank_lt p a b hlt
      linarith
    · have hgt := hall a ha_up
      linarith
  · obtain ⟨s, hs⟩ : ∃ s, demandRank p a = s := ⟨_, rfl⟩
    have hcond := clique_condition p j a s hs ha
    obtain ⟨sb, hsb⟩ : ∃ sb, demandRank p b = sb := ⟨_, rfl⟩
    have hsb_le : sb + 1 ≤ p.nI := by
      have hr := rank_lt p b
      omega
    have hb_fin : InCliqueUpTo p j p.nI b := by
      unfold InClique at hb
      exact hb
    have hb_mid : InCliqueUpTo p j (sb + 1) b :=
      clique_stable_le p j b sb hsb p.nI hsb_le hb_fin
    have hle_sb_s : sb + 1 ≤ s := by omega
    have hb_up : InCliqueUpTo p j s b := clique_mono p j hle_sb_s b hb_mid
    rcases hcond with hbig | hall
    · have hge : p.d a ≤ p.d b := demand_ge_of_rank_lt p b a hlt
      linarith
    · have hgt := hall b hb_up
      linarith

private lemma mem_clique_iff (p : Params) (j : Fin p.nJ) (i : Fin p.nI) :
    i ∈ cliqueFinset p j ↔ InClique p j i := by
  classical
  unfold cliqueFinset InClique
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_big_iff (p : Params) (j : Fin p.nJ) (i : Fin p.nI) :
    i ∈ bigFinset p j ↔ p.u j / 3 < p.d i := by
  classical
  unfold bigFinset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma sum_eq_filter_card (p : Params) (v : Vars p) (h : Feasible p v)
    (S : Finset (Fin p.nI)) (j : Fin p.nJ) :
    ∑ i ∈ S, (v.x i j : ℝ) = ((S.filter (fun i => v.x i j = 1)).card : ℝ) := by
  classical
  have hterm : ∀ i ∈ S, (v.x i j : ℝ) = (if v.x i j = 1 then (1 : ℝ) else 0) := by
    intro i _
    by_cases hx : v.x i j = 1
    · simp [hx]
    · have hx0 : v.x i j = 0 := by
        rcases h.hx_bin i j with h0 | h1
        · exact h0
        · exfalso; exact hx h1
      simp [hx0]
  calc ∑ i ∈ S, (v.x i j : ℝ)
      = ∑ i ∈ S, (if v.x i j = 1 then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun i hi => hterm i hi)
    _ = ∑ i ∈ S.filter (fun i => v.x i j = 1), (1 : ℝ) := by
        rw [← Finset.sum_filter]
    _ = ((S.filter (fun i => v.x i j = 1)).card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma exists_two_of_sum_gt_one (p : Params) (v : Vars p) (h : Feasible p v)
    (S : Finset (Fin p.nI)) (j : Fin p.nJ)
    (hsum : 1 < ∑ i ∈ S, (v.x i j : ℝ)) :
    ∃ a b, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ v.x a j = 1 ∧ v.x b j = 1 := by
  classical
  have hcard_eq := sum_eq_filter_card p v h S j
  rw [hcard_eq] at hsum
  have hge : 2 ≤ (S.filter (fun i => v.x i j = 1)).card := by
    by_contra hcon
    push_neg at hcon
    have hle : (S.filter (fun i => v.x i j = 1)).card ≤ 1 := by omega
    have hleR : ((S.filter (fun i => v.x i j = 1)).card : ℝ) ≤ 1 := by
      exact_mod_cast hle
    linarith
  obtain ⟨a, ha_mem0, b, hb_mem0, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (S.filter (fun i => v.x i j = 1)).card)
  simp only [Finset.mem_filter] at ha_mem0 hb_mem0
  exact ⟨a, b, ha_mem0.1, hb_mem0.1, hne, ha_mem0.2, hb_mem0.2⟩

private lemma clique_sum_le (p : Params) (v : Vars p) (h : Feasible p v)
    (j : Fin p.nJ) (_hcard : 2 ≤ (cliqueFinset p j).card) :
    ∑ i ∈ cliqueFinset p j, (v.x i j : ℝ) ≤ (v.y j : ℝ) := by
  classical
  rcases h.hy_bin j with hy0 | hy1
  · have hy0r : (v.y j : ℝ) = 0 := by simp [hy0]
    have hx_eq : ∀ i ∈ cliqueFinset p j, (v.x i j : ℝ) = 0 := by
      intro i _
      have hle := link_le p v h i j
      rw [hy0] at hle
      have hx0 : v.x i j = 0 := by
        rcases h.hx_bin i j with h0 | h1
        · exact h0
        · omega
      simp [hx0]
    rw [Finset.sum_eq_zero hx_eq, hy0r]
  · have hy1r : (v.y j : ℝ) = 1 := by simp [hy1]
    rw [hy1r]
    by_contra hcon
    push_neg at hcon
    obtain ⟨a, b, haS, hbS, hne, ha1, hb1⟩ :=
      exists_two_of_sum_gt_one p v h (cliqueFinset p j) j hcon
    have haC : InClique p j a := (mem_clique_iff p j a).mp haS
    have hbC : InClique p j b := (mem_clique_iff p j b).mp hbS
    have hpw : p.d a + p.d b > p.u j := clique_pairwise p j a b haC hbC hne
    have hpair_le : ∑ i ∈ ({a, b} : Finset (Fin p.nI)), p.d i * (v.x i j : ℝ)
        ≤ ∑ i : Fin p.nI, p.d i * (v.x i j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => term_nonneg p v h i j)
    have hpair_eq : ∑ i ∈ ({a, b} : Finset (Fin p.nI)), p.d i * (v.x i j : ℝ)
        = p.d a + p.d b := by
      rw [Finset.sum_pair hne]
      have ea : (v.x a j : ℝ) = 1 := by simp [ha1]
      have eb : (v.x b j : ℝ) = 1 := by simp [hb1]
      rw [ea, eb, mul_one, mul_one]
    have hcap := h.hcap j
    rw [hy1r, mul_one] at hcap
    linarith

private lemma big_sum_le (p : Params) (v : Vars p) (h : Feasible p v)
    (j : Fin p.nJ) (_hcard : 3 ≤ (bigFinset p j).card) :
    ∑ i ∈ bigFinset p j, (v.x i j : ℝ) ≤ 2 * (v.y j : ℝ) := by
  classical
  rcases h.hy_bin j with hy0 | hy1
  · have hy0r : (v.y j : ℝ) = 0 := by simp [hy0]
    have hx_eq : ∀ i ∈ bigFinset p j, (v.x i j : ℝ) = 0 := by
      intro i _
      have hle := link_le p v h i j
      rw [hy0] at hle
      have hx0 : v.x i j = 0 := by
        rcases h.hx_bin i j with h0 | h1 <;> omega
      simp [hx0]
    rw [Finset.sum_eq_zero hx_eq, hy0r, mul_zero]
  · have hy1r : (v.y j : ℝ) = 1 := by simp [hy1]
    rw [hy1r, mul_one]
    by_contra hcon
    push_neg at hcon
    have hcard_eq := sum_eq_filter_card p v h (bigFinset p j) j
    rw [hcard_eq] at hcon
    have hge3 : 3 ≤ ((bigFinset p j).filter (fun i => v.x i j = 1)).card := by
      by_contra hcon2
      push_neg at hcon2
      have hle_nat : ((bigFinset p j).filter (fun i => v.x i j = 1)).card ≤ 2 := by
        omega
      have hleR : (((bigFinset p j).filter (fun i => v.x i j = 1)).card : ℝ) ≤ 2 := by
        exact_mod_cast hle_nat
      linarith
    have hpos : 0 < ((bigFinset p j).filter (fun i => v.x i j = 1)).card := by
      omega
    obtain ⟨a0, ha0_mem⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter] at ha0_mem
    have ha0_big : p.u j / 3 < p.d a0 := (mem_big_iff p j a0).mp ha0_mem.1
    have ha0r : (v.x a0 j : ℝ) = 1 := by simp [ha0_mem.2]
    have hw_le : ∀ i ∈ bigFinset p j, (p.u j / 3) * (v.x i j : ℝ) ≤ p.d i * (v.x i j : ℝ) := by
      intro i hi
      have hdi : p.u j / 3 < p.d i := (mem_big_iff p j i).mp hi
      exact mul_le_mul_of_nonneg_right (le_of_lt hdi) (x_cast_nonneg p v h i j)
    have hw_lt : (p.u j / 3) * (v.x a0 j : ℝ) < p.d a0 * (v.x a0 j : ℝ) := by
      rw [ha0r, mul_one, mul_one]
      exact ha0_big
    have hstrict : ∑ i ∈ bigFinset p j, (p.u j / 3) * (v.x i j : ℝ)
        < ∑ i ∈ bigFinset p j, p.d i * (v.x i j : ℝ) :=
      Finset.sum_lt_sum (fun i hi => hw_le i hi) ⟨a0, ha0_mem.1, hw_lt⟩
    have hmul : (p.u j / 3) * ∑ i ∈ bigFinset p j, (v.x i j : ℝ)
        = ∑ i ∈ bigFinset p j, (p.u j / 3) * (v.x i j : ℝ) := by
      rw [Finset.mul_sum]
    have hle_all : ∑ i ∈ bigFinset p j, p.d i * (v.x i j : ℝ)
        ≤ ∑ i : Fin p.nI, p.d i * (v.x i j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => term_nonneg p v h i j)
    have hcap := h.hcap j
    rw [hy1r, mul_one] at hcap
    have hsum_ge : (3 : ℝ) ≤ ∑ i ∈ bigFinset p j, (v.x i j : ℝ) := by
      have h3 : ((3 : ℕ) : ℝ) ≤ ((((bigFinset p j).filter (fun i => v.x i j = 1)).card : ℕ) : ℝ) := by
        exact_mod_cast hge3
      rw [← hcard_eq] at h3
      simpa using h3
    have hu_nn : 0 ≤ p.u j := p.hu_nn j
    have hw_nn : (0 : ℝ) ≤ p.u j / 3 := div_nonneg hu_nn (by norm_num)
    have hge : p.u j ≤ (p.u j / 3) * ∑ i ∈ bigFinset p j, (v.x i j : ℝ) := by
      have hmul3 : (p.u j / 3) * 3 = p.u j := by ring
      have hle_mul : (p.u j / 3) * 3 ≤ (p.u j / 3) * ∑ i ∈ bigFinset p j, (v.x i j : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_ge hw_nn
      linarith
    linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hF : Feasible p v := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cap_global p v hF
  · intro w hw
    exact slots_global p v hF w hw
  · intro i j
    exact link_le p v hF i j
  · intro i j hlt
    exact too_big_le p v hF i j hlt
  · intro j hcard
    exact clique_sum_le p v hF j hcard
  · intro j hcard
    exact big_sum_le p v hF j hcard
