/- LIBRARY LABELS
name:       paper_sage_opus_agent
claim:      valid
problem:    cwlp
python:     paper_sage_opus_agent.py   (the cut's Python code and idea, next to this file)
idea:       (see the comments of the code)
families:   total capacity covers demand; slot cover; strong linking; fixing x = 0; conflict clique
labels:     total capacity (aggregate demand cover); slot bound by demand threshold (floor(u/w) cover); strong linking x <= y; too-big customer fixing (d > u implies x = 0); greedy conflict clique on pairwise-incompatible customers; one-third bound (at most 2 customers with d > u/3)
techniques: each customer is assigned to exactly one warehouse, so summing demand over warehouses gives total demand; assigned demand at a warehouse fits in u_j * y_j by the capacity constraint; swapping the order of double sums over customers and warehouses; if y_j = 0 then every x_ij is 0 because x_ij is binary and a single assigned customer would need d_i <= 0; number of customers with d >= w assigned to j is at most floor(u_j / w) * y_j via card times w <= sum of demands; pairwise conflicting customers (u < d_a + d_b) cannot both be assigned to the same open warehouse; greedy foldl invariant: the clique list stays Nodup and pairwise conflicting; three assigned customers with d > u/3 would exceed capacity u, giving a contradiction
summary:    The cut bundles six valid inequality families for CWLP: total capacity, slot bounds by top demand thresholds, x <= y linking, too-big fixings, greedy clique constraints per warehouse, and a one-third bound. Each is proved from the feasibility constraints (assignment, capacity, binarity) by bounding the number of customers assigned to a warehouse, using a foldl invariant to show the greedy clique is pairwise conflicting.
lines:      206 (proof part 169)
prover:     opus agent   source: paper_sage_opus_agent   added: 2026-11-30
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma x_nonneg {p : Params} {v : Vars p} (hv : Feasible p v) (i : Fin p.nI)
  lemma sum_d_le {p : Params} {v : Vars p} (hv : Feasible p v) (j : Fin p.nJ)
  lemma x_le_y {p : Params} {v : Vars p} (hv : Feasible p v) (i : Fin p.nI)
  lemma sum_x_eq_card {p : Params} {v : Vars p} (hv : Feasible p v) (j : Fin p.nJ)
  lemma sum_closed {p : Params} {v : Vars p} (hv : Feasible p v) (j : Fin p.nJ)
  lemma capacity {p : Params} {v : Vars p} (hv : Feasible p v)
  lemma slots {p : Params} {v : Vars p} (hv : Feasible p v) (w : ℝ) (hw : 0 < w)
  lemma clique_bound {p : Params} {v : Vars p} (hv : Feasible p v) (j : Fin p.nJ)
  lemma third {p : Params} {v : Vars p} (hv : Feasible p v) (j : Fin p.nJ)
  lemma foldl_inv {α β : Type} (P : α → Prop) (f : α → β → α)
  lemma clique_inv (p : Params) (j : Fin p.nJ)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Cwlp

open BigOperators Finset

namespace EvoCut.Cwlp.CutProof

/-- Customers sorted by decreasing demand, ties kept in increasing index order (Python's stable `sorted(I, key=-d[i])`). -/
noncomputable def byDemand (p : Params) : List (Fin p.nI) :=
  (List.finRange p.nI).mergeSort (fun a b => decide (p.d b ≤ p.d a))

open Classical in
/-- Greedy conflict set of warehouse `j`: the customers with `d > u/2`, then each other customer (in `byDemand` order) that conflicts with all those already in it. -/
noncomputable def clique (p : Params) (j : Fin p.nJ) : List (Fin p.nI) :=
  (byDemand p).foldl
    (fun cl i => if i ∉ cl ∧ ∀ k ∈ cl, p.u j < p.d i + p.d k then cl ++ [i] else cl)
    ((byDemand p).filter (fun i => decide (p.u j / 2 < p.d i)))

open Classical in
/-- The (at most 8) largest distinct demand values: demand values with fewer than 8 distinct demand values strictly above them. -/
noncomputable def topDemands (p : Params) : Finset ℝ :=
  (univ.image p.d).filter (fun w => ((univ.image p.d).filter (fun w' => w < w')).card < 8)

open Classical in
/-- The SAGE-CWLP cuts: total capacity, slot bounds, linking, too-big, clique and one-third constraints. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∑ j : Fin p.nJ, p.u j * (v.y j : ℝ) ≥ ∑ i : Fin p.nI, p.d i) ∧
  (∀ w ∈ topDemands p,
    ∑ j : Fin p.nJ, ((⌊p.u j / w⌋ : ℤ) : ℝ) * (v.y j : ℝ)
      ≥ ((univ.filter (fun i : Fin p.nI => w ≤ p.d i)).card : ℝ)) ∧
  (∀ (i : Fin p.nI) (j : Fin p.nJ), v.x i j ≤ v.y j) ∧
  (∀ (i : Fin p.nI) (j : Fin p.nJ), p.d i > p.u j → v.x i j ≤ 0) ∧
  (∀ j : Fin p.nJ, 2 ≤ (clique p j).length →
    ((clique p j).map (fun i => v.x i j)).sum ≤ v.y j) ∧
  (∀ j : Fin p.nJ, 3 ≤ (univ.filter (fun i : Fin p.nI => p.d i > p.u j / 3)).card →
    ∑ i ∈ univ.filter (fun i : Fin p.nI => p.d i > p.u j / 3), v.x i j ≤ 2 * v.y j)

private lemma x_nonneg {p : Params} {v : Vars p} (hv : Feasible p v) (i : Fin p.nI)
    (j : Fin p.nJ) : 0 ≤ v.x i j := by
  rcases hv.hx_bin i j with h | h <;> omega

/-- The demands of customers assigned to `j` fit in `u j * y j`. -/
private lemma sum_d_le {p : Params} {v : Vars p} (hv : Feasible p v) (j : Fin p.nJ)
    (T : Finset (Fin p.nI)) (hT : ∀ i ∈ T, v.x i j = 1) :
    ∑ i ∈ T, p.d i ≤ p.u j * (v.y j : ℝ) := by
  calc ∑ i ∈ T, p.d i = ∑ i ∈ T, p.d i * (v.x i j : ℝ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hT i hi]; simp
    _ ≤ ∑ i, p.d i * (v.x i j : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro i _ _
        exact mul_nonneg (p.hd_pos i).le (by exact_mod_cast x_nonneg hv i j)
    _ ≤ _ := hv.hcap j

private lemma x_le_y {p : Params} {v : Vars p} (hv : Feasible p v) (i : Fin p.nI)
    (j : Fin p.nJ) : v.x i j ≤ v.y j := by
  rcases hv.hx_bin i j with h | h
  · rw [h]; rcases hv.hy_bin j with h' | h' <;> omega
  · rcases hv.hy_bin j with h' | h'
    · exfalso
      have := sum_d_le hv j {i} (by simpa using h)
      rw [h'] at this; simp at this; linarith [p.hd_pos i]
    · omega

private lemma sum_x_eq_card {p : Params} {v : Vars p} (hv : Feasible p v) (j : Fin p.nJ)
    (S : Finset (Fin p.nI)) :
    ∑ i ∈ S, v.x i j = ((S.filter fun i => v.x i j = 1).card : ℤ) := by
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hv.hx_bin i j with h | h <;> simp [h]

private lemma sum_closed {p : Params} {v : Vars p} (hv : Feasible p v) (j : Fin p.nJ)
    (S : Finset (Fin p.nI)) (hy : v.y j = 0) : ∑ i ∈ S, v.x i j = 0 :=
  Finset.sum_eq_zero fun i _ => by
    have := x_le_y hv i j; have := x_nonneg hv i j; omega

private lemma capacity {p : Params} {v : Vars p} (hv : Feasible p v) :
    ∑ j, p.u j * (v.y j : ℝ) ≥ ∑ i, p.d i := by
  calc ∑ i, p.d i = ∑ i, ∑ j, p.d i * (v.x i j : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        have : (∑ j, (v.x i j : ℝ)) = 1 := by exact_mod_cast hv.hassign i
        rw [this, mul_one]
    _ = ∑ j, ∑ i, p.d i * (v.x i j : ℝ) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun j _ => hv.hcap j

private lemma slots {p : Params} {v : Vars p} (hv : Feasible p v) (w : ℝ) (hw : 0 < w)
    (A : Finset (Fin p.nI)) (hA : ∀ i ∈ A, w ≤ p.d i) :
    ∑ j, ((⌊p.u j / w⌋ : ℤ) : ℝ) * (v.y j : ℝ) ≥ (A.card : ℝ) := by
  have h1 : (A.card : ℝ) = ∑ j, ((∑ i ∈ A, v.x i j : ℤ) : ℝ) := by
    rw [Finset.card_eq_sum_ones]; push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact_mod_cast (hv.hassign i).symm
  rw [h1, ge_iff_le]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases hv.hy_bin j with hy | hy
  · rw [sum_closed hv j A hy, hy]; simp
  · rw [sum_x_eq_card hv, hy]
    set T := A.filter fun i => v.x i j = 1
    have hT := sum_d_le hv j T (fun i hi => (Finset.mem_filter.1 hi).2)
    rw [hy] at hT
    have hlow : (T.card : ℝ) * w ≤ ∑ i ∈ T, p.d i := by
      rw [← nsmul_eq_mul]
      apply Finset.card_nsmul_le_sum
      intro i hi
      exact hA i (Finset.mem_filter.1 hi).1
    have h2 : (T.card : ℝ) ≤ p.u j / w := by
      rw [le_div_iff₀ hw]; push_cast at hT; linarith
    have h3 : (T.card : ℤ) ≤ ⌊p.u j / w⌋ := Int.le_floor.2 (by exact_mod_cast h2)
    have h4 : ((T.card : ℤ) : ℝ) ≤ ((⌊p.u j / w⌋ : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at h4 ⊢; linarith

private lemma clique_bound {p : Params} {v : Vars p} (hv : Feasible p v) (j : Fin p.nJ)
    (S : Finset (Fin p.nI)) (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → p.u j < p.d a + p.d b) :
    ∑ i ∈ S, v.x i j ≤ v.y j := by
  rcases hv.hy_bin j with hy | hy
  · rw [sum_closed hv j S hy, hy]
  · rw [sum_x_eq_card hv, hy]
    by_contra hlt; push_neg at hlt
    have h1 : 1 < (S.filter fun i => v.x i j = 1).card := by exact_mod_cast hlt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1
    have h2 := sum_d_le hv j {a, b} (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      exacts [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2])
    rw [Finset.sum_pair hab, hy] at h2
    have h3 := hS a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab
    push_cast at h2; linarith

private lemma third {p : Params} {v : Vars p} (hv : Feasible p v) (j : Fin p.nJ)
    (S : Finset (Fin p.nI)) (hS : ∀ i ∈ S, p.d i > p.u j / 3) :
    ∑ i ∈ S, v.x i j ≤ 2 * v.y j := by
  rcases hv.hy_bin j with hy | hy
  · rw [sum_closed hv j S hy, hy]; simp
  · rw [sum_x_eq_card hv, hy]
    by_contra hlt; push_neg at hlt
    set T := S.filter fun i => v.x i j = 1
    have h1 : (3 : ℝ) ≤ T.card := by
      have : (3 : ℤ) ≤ T.card := by omega
      exact_mod_cast this
    have hne : T.Nonempty := by
      rw [← Finset.card_pos]; exact_mod_cast (by linarith : (0 : ℝ) < T.card)
    have h2 := sum_d_le hv j T (fun i hi => (Finset.mem_filter.1 hi).2)
    rw [hy] at h2
    have h3 : ∑ i ∈ T, p.u j / 3 < ∑ i ∈ T, p.d i :=
      Finset.sum_lt_sum_of_nonempty hne fun i hi => hS i (Finset.mem_filter.1 hi).1
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    push_cast at h2
    nlinarith [p.hu_nn j]

private lemma foldl_inv {α β : Type} (P : α → Prop) (f : α → β → α)
    (hf : ∀ a b, P a → P (f a b)) : ∀ (l : List β) (a : α), P a → P (l.foldl f a)
  | [], _, h => h
  | b :: l, a, h => foldl_inv P f hf l (f a b) (hf a b h)

private lemma clique_inv (p : Params) (j : Fin p.nJ) :
    (clique p j).Nodup ∧
      ∀ a ∈ clique p j, ∀ b ∈ clique p j, a ≠ b → p.u j < p.d a + p.d b := by
  unfold clique
  apply foldl_inv (fun cl : List (Fin p.nI) =>
    cl.Nodup ∧ ∀ a ∈ cl, ∀ b ∈ cl, a ≠ b → p.u j < p.d a + p.d b)
  · rintro cl i ⟨hnd, hpw⟩
    split_ifs with h
    · refine ⟨?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton i, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        rintro rfl; exact h.1 ha
      · intro a ha b hb hab
        simp only [List.mem_append, List.mem_singleton] at ha hb
        rcases ha with ha | rfl <;> rcases hb with hb | rfl
        · exact hpw a ha b hb hab
        · have := h.2 a ha; linarith
        · exact h.2 b hb
        · exact absurd rfl hab
    · exact ⟨hnd, hpw⟩
  · refine ⟨List.Nodup.filter _ ((List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_finRange _)), ?_⟩
    intro a ha b hb _
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    linarith [ha.2, hb.2]

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hv
  have hv : Feasible p v := hv
  refine ⟨capacity hv, ?_, x_le_y hv, ?_, ?_, ?_⟩
  · intro w hw
    simp only [topDemands, Finset.mem_filter, Finset.mem_image] at hw
    obtain ⟨⟨i, _, rfl⟩, _⟩ := hw
    exact slots hv _ (p.hd_pos i) _ (fun k hk => (Finset.mem_filter.1 hk).2)
  · intro i j hij
    rcases hv.hx_bin i j with h | h
    · omega
    · exfalso
      have := sum_d_le hv j {i} (by simpa using h)
      rcases hv.hy_bin j with hy | hy <;> rw [hy] at this <;> simp at this <;>
        linarith [p.hd_pos i, p.hu_nn j]
  · intro j _
    obtain ⟨hnd, hpw⟩ := clique_inv p j
    rw [← List.sum_toFinset _ hnd]
    exact clique_bound hv j _ (by simpa using hpw)
  · intro j _
    exact third hv j _ (fun i hi => (Finset.mem_filter.1 hi).2)
