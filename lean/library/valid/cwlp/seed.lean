/- LIBRARY LABELS
name:       seed
claim:      valid
problem:    cwlp
python:     seed.py   (the cut's Python code and idea, next to this file)
idea:       Minimum number of open warehouses: the open warehouses must hold the total demand, so at least k_min of them are open, k_min being the smallest k whose k largest capacities sum to the total demand: sum_j y[j] >= k_min. Valid for every feasible solution; the LP can open fractions of warehouses, which this integer count forbids.
families:   minimum number of warehouses
labels:     minimum number of open facilities (cardinality cover cut); capacity-cover cardinality inequality on sum of y; facility cover by capacity
techniques: each customer's assignment sums to 1, so demand splits across facilities; capacity constraints summed over facilities bound total demand by capacity of open facilities; swapping the double sum over customers and facilities (Finset.sum_comm); binary y: sum of capacity times y equals sum of capacity over the set of open facilities; binary y: sum of y equals the cardinality of the open set; total demand is positive, so the open set is nonempty; the open set is a cover of size card, so a cover exists with size between 1 and nJ; induction on n to extract the smallest k with CanCover
summary:    The cut states that the number of open warehouses is at least k_min, the smallest k for which some k warehouses have total capacity covering total demand. The proof shows the open set covers total demand by summing assignment and capacity constraints, so it is a nonempty cover, then takes the minimal cover size by induction and compares it with the cardinality of the open set, which equals the sum of the binary y.
lines:      161 (proof part 147)
prover:     muse-spark-1.3-contributor loop   source: seed   added: 2026-11-30
lemmas:
  def CanCover (p : Params) (k : ℕ) : Prop := ∃ S : Finset (Fin p.nJ), S.card = k ∧ ∑ j ∈ S, p.u j ≥ totalDemand p
  def Cut (p : Params) (v : Vars p) : Prop := ∃ k : ℕ, 1 ≤ k ∧ k ≤ p.nJ ∧ CanCover p k ∧ (∀ k' : ℕ, 1 ≤ k' → k' < k → ¬ CanCover p k') ∧ (∑ j : Fin p.nJ, v.y j) ≥ (k : ℤ)
  lemma totalDemand_pos (p : Params) : 0 < totalDemand p
  lemma card_eq_sum_y (p : Params) (v : Vars p)
  lemma sum_u_filter (p : Params) (v : Vars p)
  lemma demand_le_open (p : Params) (v : Vars p) (h : Feasible p v)
  lemma exists_min_cover (p : Params) : ∀ (n : ℕ),
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Cwlp

open BigOperators Finset

namespace EvoCut.Cwlp.CutProof

/-- Total demand of all customers. -/
noncomputable def totalDemand (p : Params) : ℝ := ∑ i : Fin p.nI, p.d i
/-- Some k warehouses cover the total demand, i.e. sum of k largest capacities ≥ total. -/
def CanCover (p : Params) (k : ℕ) : Prop := ∃ S : Finset (Fin p.nJ), S.card = k ∧ ∑ j ∈ S, p.u j ≥ totalDemand p
/-- At least k_min open warehouses, where k_min is the smallest k with k largest capacities covering total demand. -/
def Cut (p : Params) (v : Vars p) : Prop := ∃ k : ℕ, 1 ≤ k ∧ k ≤ p.nJ ∧ CanCover p k ∧ (∀ k' : ℕ, 1 ≤ k' → k' < k → ¬ CanCover p k') ∧ (∑ j : Fin p.nJ, v.y j) ≥ (k : ℤ)

private lemma totalDemand_pos (p : Params) : 0 < totalDemand p := by
  unfold totalDemand
  apply Finset.sum_pos (fun i _ => p.hd_pos i)
  exact ⟨⟨0, p.hnI⟩, Finset.mem_univ _⟩

private lemma card_eq_sum_y (p : Params) (v : Vars p)
    (hy : ∀ j : Fin p.nJ, v.y j = 0 ∨ v.y j = 1) :
    ((Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1)).card : ℤ) = ∑ j, v.y j := by
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1), v.y j
      = ((Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1)).card : ℤ) := by
    have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1), v.y j
        = ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1), (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => ¬ v.y j = 1), v.y j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjN : ¬ v.y j = 1 := (Finset.mem_filter.mp hj).2
    rcases hy j with h0 | h1
    · exact h0
    · exact absurd h1 hjN
  have hsum := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin p.nJ)) (fun j => v.y j = 1) (fun j => v.y j)
  rw [h1, h2, add_zero] at hsum
  exact hsum

private lemma sum_u_filter (p : Params) (v : Vars p)
    (hy : ∀ j : Fin p.nJ, v.y j = 0 ∨ v.y j = 1) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1), p.u j
      = ∑ j : Fin p.nJ, p.u j * (v.y j : ℝ) := by
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1), p.u j * (v.y j : ℝ)
      = ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1), p.u j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj1 : v.y j = 1 := (Finset.mem_filter.mp hj).2
    rw [hj1]
    simp
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1), p.u j * (v.y j : ℝ)
      = ∑ j : Fin p.nJ, p.u j * (v.y j : ℝ) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hjN
    have hjN' : ¬ v.y j = 1 := by
      intro hcon
      exact hjN (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcon⟩)
    rcases hy j with h0 | h1
    · rw [h0]
      simp
    · exact absurd h1 hjN'
  rw [h1] at h2
  exact h2

private lemma demand_le_open (p : Params) (v : Vars p) (h : Feasible p v) :
    totalDemand p ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1), p.u j := by
  have hcast : ∀ i : Fin p.nI, ∑ j : Fin p.nJ, (v.x i j : ℝ) = 1 := by
    intro i
    have h1 := h.hassign i
    have h2 : ((∑ j : Fin p.nJ, v.x i j : ℤ) : ℝ) = 1 := by exact_mod_cast h1
    push_cast at h2
    exact h2
  have hper : ∀ i : Fin p.nI, p.d i = ∑ j : Fin p.nJ, p.d i * (v.x i j : ℝ) := by
    intro i
    rw [← Finset.mul_sum, hcast i, mul_one]
  have htotal_eq : totalDemand p
      = ∑ j : Fin p.nJ, ∑ i : Fin p.nI, p.d i * (v.x i j : ℝ) := by
    unfold totalDemand
    calc ∑ i : Fin p.nI, p.d i
        = ∑ i : Fin p.nI, ∑ j : Fin p.nJ, p.d i * (v.x i j : ℝ) :=
          Finset.sum_congr rfl (fun i _ => hper i)
      _ = ∑ j : Fin p.nJ, ∑ i : Fin p.nI, p.d i * (v.x i j : ℝ) := Finset.sum_comm
  have hle1 : ∑ j : Fin p.nJ, ∑ i : Fin p.nI, p.d i * (v.x i j : ℝ)
      ≤ ∑ j : Fin p.nJ, p.u j * (v.y j : ℝ) :=
    Finset.sum_le_sum (fun j _ => h.hcap j)
  have hle2 : ∑ j : Fin p.nJ, p.u j * (v.y j : ℝ)
      = ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1), p.u j :=
    (sum_u_filter p v h.hy_bin).symm
  rw [htotal_eq]
  calc ∑ j : Fin p.nJ, ∑ i : Fin p.nI, p.d i * (v.x i j : ℝ)
      ≤ ∑ j : Fin p.nJ, p.u j * (v.y j : ℝ) := hle1
    _ = ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1), p.u j := hle2

private lemma exists_min_cover (p : Params) : ∀ (n : ℕ),
    (∃ k, 1 ≤ k ∧ k ≤ n ∧ CanCover p k) →
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ CanCover p k ∧
      (∀ k' : ℕ, 1 ≤ k' → k' < k → ¬ CanCover p k') := by
  intro n
  induction n with
  | zero =>
    intro h
    obtain ⟨k, hk1, hkle, _⟩ := h
    omega
  | succ n ih =>
    intro h
    by_cases h' : ∃ k, 1 ≤ k ∧ k ≤ n ∧ CanCover p k
    · obtain ⟨k, hk1, hkle_n, hkC, hkmin⟩ := ih h'
      exact ⟨k, hk1, by omega, hkC, hkmin⟩
    · obtain ⟨k, hk1, hkle, hkC⟩ := h
      have hkeq : k = n + 1 := by
        by_contra hne
        have hle_n : k ≤ n := by omega
        exact h' ⟨k, hk1, hle_n, hkC⟩
      refine ⟨n + 1, by omega, by omega, hkeq ▸ hkC, ?_⟩
      intro k' hk1' hklt hC'
      have hle_n : k' ≤ n := by omega
      exact h' ⟨k', hk1', hle_n, hC'⟩

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hF : Feasible p v := h
  have hle_open : totalDemand p
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1), p.u j :=
    demand_le_open p v hF
  have hcard_le : (Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1)).card ≤ p.nJ := by
    have h1 := Finset.card_le_univ (Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1))
    rwa [Fintype.card_fin] at h1
  have hne : (Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1)).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1), p.u j = 0 := by
      rw [hcon]
      simp
    rw [hsum0] at hle_open
    have hpos := totalDemand_pos p
    linarith
  have hcard_ge : 1 ≤ (Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1)).card := by
    have hposcard := Finset.card_pos.mpr hne
    omega
  have hCan : CanCover p (Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1)).card :=
    ⟨Finset.univ.filter _, rfl, hle_open⟩
  have hex : ∃ k, 1 ≤ k ∧ k ≤ p.nJ ∧ CanCover p k :=
    ⟨_, hcard_ge, hcard_le, hCan⟩
  obtain ⟨kmin, hk1, hkle, hkC, hkmin⟩ := exists_min_cover p p.nJ hex
  have hsum_eq : ((Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1)).card : ℤ)
      = ∑ j, v.y j :=
    card_eq_sum_y p v hF.hy_bin
  have hle_k : kmin ≤ (Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1)).card := by
    by_contra hcon
    push_neg at hcon
    exact hkmin _ hcard_ge hcon hCan
  have hle_int : (kmin : ℤ) ≤ ∑ j : Fin p.nJ, v.y j := by
    have hcast : (kmin : ℤ)
        ≤ ((Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1)).card : ℤ) := by
      exact_mod_cast hle_k
    rw [hsum_eq] at hcast
    exact hcast
  exact ⟨kmin, hk1, hkle, hkC, hkmin, hle_int⟩
