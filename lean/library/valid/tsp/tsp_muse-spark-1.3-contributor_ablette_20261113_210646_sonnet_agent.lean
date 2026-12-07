/- LIBRARY LABELS
name:       tsp_muse-spark-1.3-contributor_ablette_20261113_210646_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_muse-spark-1.3-contributor_ablette_20261113_210646_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Intersection of the common core max 1-tree/incident bound, dense Bi incident bounds, successor-conditioned in/out bounds, depot-coupled MTZ and cheap-star DFJ, merging the free strengths: Parent-2 stronger global max(sumBi/2,sOut,sIn,MST+B1) at no extra size, and Parent-2 de-duplicated bidirectional Desrochers-Laporte with redundant 2-cycles skipped, extended to Parent-1 broader K=5 coverage. Depo...
families:   subtour on node sets; depot position bounds; lifted MTZ; 2-cycle elimination; objective lower bound
labels:     Subtour elimination on node sets (small sets, DFJ); Lifted MTZ bounds on position variables (depot-adjacent); Lifted MTZ precedence for nearest-neighbour pairs (Desrochers-Laporte); 2-cycle elimination x_ij + x_ji <= 1; Incident-arc cost lower bound per city (two cheapest in/out arcs); Global objective lower bound (incident, nearest-arc, MST-based)
techniques: every city has exactly one successor, since a row sum of binaries equal to 1 has one nonzero term; successor map is injective hence bijective, so every city has a unique predecessor; row and column cost sums collapse to the cost of the successor and predecessor arc; MTZ positions increase by exactly 1 along the tour, telescoping sum of slacks forces equality; any successor-closed nonempty node set has size at least n; subtour elimination: arcs inside a proper subset S number at most |S|-1; no 2-cycles because {i, next i} would be a closed set of size 2 < n; sorted-by-cost list head and second element give a lower bound on the cost of any chosen arc pair, with case split on equal first elements
summary:    The cut bundles valid inequalities for TSP: objective lower bounds from cheapest incident arcs and MST, depot-adjacent MTZ bounds, small-set subtour eliminations, lifted MTZ constraints for nearest neighbours, and 2-cycle eliminations. The proof shows a feasible point is a Hamiltonian cycle given by a bijective successor map with MTZ positions increasing by one, derives subtour/2-cycle bounds from successor-closed sets having size at least n, and bounds the incident-cost terms using the sorted cost lists.
lines:      938 (proof part 837)
prover:     sonnet agent   source: tsp_muse-spark-1.3-contributor_ablette_20261113_210646_sonnet_agent   added: 2026-12-05
lemmas:
  def wMin (p : Params) (a b : Fin p.n) : ℝ := min (p.c a b) (p.c b a)
  def node2 (p : Params) : Fin p.n := ⟨1, by have := p.hn; omega⟩
  def primInit (p : Params) : Finset (Fin p.n) × (Fin p.n → ℝ) × ℝ
  def subSum (p : Params) (v : Vars p) (S : Finset (Fin p.n)) : ℤ
  def dlCovered (p : Params) (i j : Fin p.n) : Prop
  def Cut (p : Params) (v : Vars p) : Prop
  lemma eq_zero_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
  lemma ex_one (h : Feasible p v) (i : Fin p.n) : ∃ j, v.x i j = 1
  lemma x_nxt (h : Feasible p v) (i : Fin p.n) : v.x i (nxt h i) = 1
  lemma x_eq (h : Feasible p v) (i j : Fin p.n)
  lemma xr_eq (h : Feasible p v) (i j : Fin p.n)
  lemma nxt_ne (h : Feasible p v) (i : Fin p.n) : nxt h i ≠ i
  lemma nxt_inj (h : Feasible p v) : Function.Injective (nxt h)
  lemma nxt_bij (h : Feasible p v) : Function.Bijective (nxt h)
  lemma tele (h : Feasible p v)
  lemma u_nxt (h : Feasible p v) {i : Fin p.n} (hi : nxt h i ≠ depot p)
  lemma u_last (h : Feasible p v) {i : Fin p.n} (hi : nxt h i = depot p)
  lemma closed_card (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
  lemma inner_sum (h : Feasible p v) (S : Finset (Fin p.n)) (a : Fin p.n)
  lemma dfj (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
  lemma sub_le (h : Feasible p v) (S : Finset (Fin p.n)) (k : ℕ) (hne : S.Nonempty)
  lemma no2 (h : Feasible p v) (i : Fin p.n) : nxt h (nxt h i) ≠ i
  lemma nxt_prv (h : Feasible p v) (i : Fin p.n) : nxt h (prv h i) = i
  lemma xr_eq' (h : Feasible p v) (i j : Fin p.n)
  lemma prv_ne (h : Feasible p v) (i : Fin p.n) : prv h i ≠ i
  lemma nxt_ne_prv (h : Feasible p v) (i : Fin p.n) : nxt h i ≠ prv h i
  lemma row_sum (h : Feasible p v) (i : Fin p.n) (g : Fin p.n → ℝ)
  lemma col_sum (h : Feasible p v) (i : Fin p.n) (g : Fin p.n → ℝ)
  lemma obj_eq (h : Feasible p v) : obj p v = ∑ i, p.c i (nxt h i)
  lemma obj_eq' (h : Feasible p v) : obj p v = ∑ i, p.c (prv h i) i
  lemma obj_cut (h : Feasible p v)
  lemma two_obj (h : Feasible p v)
  lemma x_one (h : Feasible p v) {i j : Fin p.n} (e : nxt h i = j) : v.x i j = 1
  lemma x_zero (h : Feasible p v) {i j : Fin p.n} (e : nxt h i ≠ j) : v.x i j = 0
  lemma sortL_pw {n : ℕ} (k : Fin n → ℝ) (l : List (Fin n))
  lemma outSorted_pw (p : Params) (i : Fin p.n)
  lemma inSorted_pw (p : Params) (i : Fin p.n)
  lemma outSorted_mem (p : Params) (i j : Fin p.n) : j ∈ outSorted p i ↔ j ≠ i
  lemma inSorted_mem (p : Params) (i j : Fin p.n) : j ∈ inSorted p i ↔ j ≠ i
  lemma outSorted_len (p : Params) (i : Fin p.n) : 3 ≤ (outSorted p i).length
  lemma inSorted_len (p : Params) (i : Fin p.n) : 3 ≤ (inSorted p i).length
  lemma star2 {α : Type} [DecidableEq α] (k1 k2 : α → ℝ) (L1 L2 : List α)
  lemma first2 {α : Type} [DecidableEq α] (k : α → ℝ) (L : List α)
  lemma Bi_le {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  def offD (p : Params) : Finset (Fin p.n) := Finset.univ.erase (depot p)
  lemma mem_offD {i : Fin p.n} : i ∈ offD p ↔ i ≠ depot p := by simp [offD]
  lemma card_offD (p : Params) : (offD p).card = p.n - 1 := by simp [offD]
  lemma node2_ne : node2 p ≠ depot p
  lemma wMin_comm (a b : Fin p.n) : wMin p a b = wMin p b a := min_comm _ _
  def PInv (s : Finset (Fin p.n) × (Fin p.n → ℝ) × ℝ) (A : Finset (Fin p.n)) : Prop
  lemma primStep_spec (s : Finset (Fin p.n) × (Fin p.n → ℝ) × ℝ)
  lemma prim_step (s : Finset (Fin p.n) × (Fin p.n → ℝ) × ℝ) (A : Finset (Fin p.n))
  lemma prim_init : PInv (primInit p) {node2 p}
  def Redge (g : Fin p.n → Fin p.n) (J : Finset (Fin p.n)) (a b : Fin p.n) : Prop
  lemma Redge_symm (g : Fin p.n → Fin p.n) (J : Finset (Fin p.n))
  lemma first_entry (g : Fin p.n → Fin p.n) (J A : Finset (Fin p.n)) {k a : Fin p.n}
  lemma reroute (g : Fin p.n → Fin p.n) (J A : Finset (Fin p.n)) {v y z i0 : Fin p.n}
  lemma exchange (g : Fin p.n → Fin p.n) (A J : Finset (Fin p.n))
  lemma prim_bound (g : Fin p.n → Fin p.n)
  lemma reach_tour (h : Feasible p v)
  lemma mst_le (h : Feasible p v)
  lemma tree_le (h : Feasible p v) : mstW p + Bi p (depot p) ≤ obj p v
  lemma lowerB_le (h : Feasible p v) : lowerB p ≤ obj p v
  lemma depot_cuts (h : Feasible p v) (i : Fin p.n) (hi : i ≠ depot p)
  lemma dl_cut (h : Feasible p v) (i j : Fin p.n) (hi : i ≠ depot p) (hj : j ≠ depot p)
  lemma two_cyc (h : Feasible p v) (i j : Fin p.n) : v.x i j + v.x j i ≤ 1
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

open Classical in
/-- Sorted list of the other cities by out-cost `c i j`, ties broken by index (Python `sorted((c[i,j], j))`). -/
noncomputable def outSorted (p : Params) (i : Fin p.n) : List (Fin p.n) :=
  List.insertionSort
    (fun a b => p.c i a < p.c i b ∨ (p.c i a = p.c i b ∧ a ≤ b))
    ((Finset.univ.erase i).toList)

open Classical in
/-- Sorted list of the other cities by in-cost `c j i`, ties broken by index. -/
noncomputable def inSorted (p : Params) (i : Fin p.n) : List (Fin p.n) :=
  List.insertionSort
    (fun a b => p.c a i < p.c b i ∨ (p.c a i = p.c b i ∧ a ≤ b))
    ((Finset.univ.erase i).toList)

/-- The k-th city of `out_sorted[i]` (0-based). -/
noncomputable def outN (p : Params) (i : Fin p.n) (k : ℕ) : Fin p.n := (outSorted p i).getD k i

/-- The k-th city of `in_sorted[i]` (0-based). -/
noncomputable def inN (p : Params) (i : Fin p.n) (k : ℕ) : Fin p.n := (inSorted p i).getD k i

/-- The incident bound `B[i]`. -/
noncomputable def Bi (p : Params) (i : Fin p.n) : ℝ :=
  if outN p i 0 ≠ inN p i 0 then p.c i (outN p i 0) + p.c (inN p i 0) i
  else min (p.c i (outN p i 0) + p.c (inN p i 1) i) (p.c i (outN p i 1) + p.c (inN p i 0) i)

/-- Symmetrised arc weight `min(c[a,b], c[b,a])`. -/
def wMin (p : Params) (a b : Fin p.n) : ℝ := min (p.c a b) (p.c b a)

/-- City 2 of the Python model (index 1), the start of Prim. -/
def node2 (p : Params) : Fin p.n := ⟨1, by have := p.hn; omega⟩

open Classical in
/-- One Prim step on cities 2..n; state is (tree, best, total). -/
noncomputable def primStep (p : Params)
    (s : Finset (Fin p.n) × (Fin p.n → ℝ) × ℝ) : Finset (Fin p.n) × (Fin p.n → ℝ) × ℝ :=
  if h : (Finset.univ.filter (fun j : Fin p.n => j ≠ depot p ∧ j ∉ s.1)).Nonempty then
    let um := (Finset.exists_min_image (Finset.univ.filter (fun j : Fin p.n => j ≠ depot p ∧ j ∉ s.1)) s.2.1 h).choose
    (insert um s.1,
     fun j => if j ∉ insert um s.1 ∧ j ≠ depot p then min (s.2.1 j) (wMin p um j) else s.2.1 j,
     s.2.2 + s.2.1 um)
  else s

/-- Initial Prim state. -/
def primInit (p : Params) : Finset (Fin p.n) × (Fin p.n → ℝ) × ℝ :=
  ({node2 p}, fun j => wMin p (node2 p) j, 0)

/-- The weight `mst` computed by Prim on cities 2..n. -/
noncomputable def mstW (p : Params) : ℝ := ((primStep p)^[p.n - 2] (primInit p)).2.2

/-- The global lower bound `lower` on the tour cost. -/
noncomputable def lowerB (p : Params) : ℝ :=
  max (max (max ((∑ i : Fin p.n, Bi p i) / 2) (∑ i : Fin p.n, p.c i (outN p i 0)))
    (∑ i : Fin p.n, p.c (inN p i 0) i)) (mstW p + Bi p (depot p))

/-- Sum of `x s t` over ordered pairs of distinct cities in `S`. -/
def subSum (p : Params) (v : Vars p) (S : Finset (Fin p.n)) : ℤ :=
  ∑ s ∈ S, ∑ t ∈ S.erase s, v.x s t

/-- Pair `{i,j}` is covered by a Desrochers-Laporte constraint. -/
def dlCovered (p : Params) (i j : Fin p.n) : Prop :=
  ∃ i' j' : Fin p.n, i' ≠ depot p ∧ j' ∈ (outSorted p i').take 5 ∧ j' ≠ depot p ∧
    ((i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i))

/-- All constraints added by the Python cut. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∑ i : Fin p.n, ∑ j ∈ Finset.univ.erase i, p.c i j * (v.x i j : ℝ) ≥ lowerB p) ∧
  (∀ i : Fin p.n,
    ∑ j ∈ Finset.univ.erase i, p.c i j * (v.x i j : ℝ)
      + ∑ j ∈ Finset.univ.erase i, p.c j i * (v.x j i : ℝ) ≥ Bi p i) ∧
  (∀ i : Fin p.n,
    ∑ j ∈ Finset.univ.erase i, p.c j i * (v.x j i : ℝ) ≥
      ∑ j ∈ Finset.univ.erase i,
        (if j ≠ inN p i 0 then p.c (inN p i 0) i else p.c (inN p i 1) i) * (v.x i j : ℝ)) ∧
  (∀ i : Fin p.n,
    ∑ j ∈ Finset.univ.erase i, p.c i j * (v.x i j : ℝ) ≥
      ∑ j ∈ Finset.univ.erase i,
        (if j ≠ outN p i 0 then p.c i (outN p i 0) else p.c i (outN p i 1)) * (v.x j i : ℝ)) ∧
  (∀ i : Fin p.n, i ≠ depot p →
    v.u i + ((p.n : ℤ) - 2) * v.x (depot p) i ≤ (p.n : ℤ) ∧
    v.u i + v.x (depot p) i ≥ 3 ∧
    v.u i - ((p.n : ℤ) - 2) * v.x i (depot p) ≥ 2 ∧
    v.u i - v.x i (depot p) ≤ (p.n : ℤ) - 1) ∧
  (4 ≤ p.n → ∀ i : Fin p.n, ∀ a b : ℕ, a < b → b < ((outSorted p i).take 4).length →
    subSum p v {i, ((outSorted p i).take 4).getD a i, ((outSorted p i).take 4).getD b i} ≤ 2) ∧
  (5 ≤ p.n → ∀ i : Fin p.n,
    subSum p v (i :: (outSorted p i).take 3).toFinset ≤ 3) ∧
  (6 ≤ p.n → ∀ i : Fin p.n,
    subSum p v (i :: (outSorted p i).take 4).toFinset ≤ 4) ∧
  (∀ i : Fin p.n, i ≠ depot p → ∀ j ∈ (outSorted p i).take 5, j ≠ depot p →
    v.u i - v.u j + (p.n : ℤ) * v.x i j + ((p.n : ℤ) - 2) * v.x j i ≤ (p.n : ℤ) - 1 ∧
    v.u j - v.u i + (p.n : ℤ) * v.x j i + ((p.n : ℤ) - 2) * v.x i j ≤ (p.n : ℤ) - 1) ∧
  (∀ i : Fin p.n, ∀ j ∈ (outSorted p i).take 5, ¬ dlCovered p i j →
    v.x i j + v.x j i ≤ 1)

/-! ### Tour structure -/

section Tour

variable {p : Params} {v : Vars p}

private lemma eq_zero_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
    (hsum : ∑ k, f k = 1) {a b : Fin n} (hab : a ≠ b) (ha : f a = 1) : f b = 0 := by
  rcases hbin b with hb | hb
  · exact hb
  · exfalso
    have hnn : ∀ k : Fin n, 0 ≤ f k := fun k => by rcases hbin k with h | h <;> omega
    have hle : ∑ k ∈ ({a, b} : Finset (Fin n)), f k ≤ ∑ k, f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hnn k)
    rw [Finset.sum_pair hab] at hle
    omega

private lemma ex_one (h : Feasible p v) (i : Fin p.n) : ∃ j, v.x i j = 1 := by
  by_contra hne
  push_neg at hne
  have h0 : ∑ k, v.x i k = 0 :=
    Finset.sum_eq_zero (fun k _ => (h.hx_bin i k).resolve_right (hne k))
  have := h.hout i
  omega

private noncomputable def nxt (h : Feasible p v) (i : Fin p.n) : Fin p.n := (ex_one h i).choose

private lemma x_nxt (h : Feasible p v) (i : Fin p.n) : v.x i (nxt h i) = 1 :=
  (ex_one h i).choose_spec

private lemma x_eq (h : Feasible p v) (i j : Fin p.n) :
    v.x i j = if j = nxt h i then 1 else 0 := by
  split_ifs with hj
  · rw [hj]; exact x_nxt h i
  · exact eq_zero_of_sum_one (f := fun k => v.x i k) (h.hx_bin i) (h.hout i) (Ne.symm hj)
      (x_nxt h i)

private lemma xr_eq (h : Feasible p v) (i j : Fin p.n) :
    (v.x i j : ℝ) = if j = nxt h i then 1 else 0 := by
  rw [x_eq h i j]; split_ifs <;> simp

private lemma nxt_ne (h : Feasible p v) (i : Fin p.n) : nxt h i ≠ i := by
  intro e
  have h1 := x_nxt h i
  rw [e, h.hx_self i] at h1
  exact absurd h1 (by norm_num)

private lemma nxt_inj (h : Feasible p v) : Function.Injective (nxt h) := by
  intro i k e
  by_contra hik
  have h1 := x_nxt h i
  have h2 := x_nxt h k
  rw [e] at h1
  have := eq_zero_of_sum_one (f := fun a => v.x a (nxt h k)) (fun a => h.hx_bin a _)
    (h.hin _) hik h1
  simp only at this
  omega

private lemma nxt_bij (h : Feasible p v) : Function.Bijective (nxt h) :=
  (nxt_inj h).bijective_of_finite

private lemma tele (h : Feasible p v) :
    (∀ i, nxt h i ≠ depot p → v.u (nxt h i) = v.u i + 1) ∧
    (∀ i, nxt h i = depot p → v.u i = p.n) := by
  set g : Fin p.n → ℤ := fun i =>
    if nxt h i = depot p then 0 else v.u (nxt h i) - v.u i - 1 with hg
  have gnn : ∀ i, 0 ≤ g i := by
    intro i
    simp only [hg]
    split_ifs with hj
    · exact le_refl _
    · by_cases hi : i = depot p
      · have h2 := h.hu_lo _ hj
        rw [hi] at h2 ⊢; rw [h.hu_depot]; omega
      · have hm := h.hmtz i (nxt h i) hi hj (nxt_ne h i).symm
        rw [x_nxt h i] at hm
        omega
  obtain ⟨i0, hi0⟩ := (nxt_bij h).2 (depot p)
  have hsum : ∑ i, (v.u (nxt h i) - v.u i - 1) = - (p.n : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Fintype.sum_bijective (nxt h) (nxt_bij h) (fun i => v.u (nxt h i)) v.u (fun _ => rfl)]
    simp
  have hsplit : ∀ i, v.u (nxt h i) - v.u i - 1 =
      g i + (if nxt h i = depot p then v.u (nxt h i) - v.u i - 1 else 0) := by
    intro i; simp only [hg]; split_ifs <;> ring
  have hsingle : ∑ i, (if nxt h i = depot p then v.u (nxt h i) - v.u i - 1 else 0) =
      v.u (depot p) - v.u i0 - 1 := by
    rw [Finset.sum_eq_single i0]
    · rw [if_pos hi0, hi0]
    · intro b _ hb
      rw [if_neg]
      intro e
      exact hb (nxt_inj h (e.trans hi0.symm))
    · intro hh; exact absurd (mem_univ _) hh
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib, hsingle,
    h.hu_depot] at hsum
  have hi0d : i0 ≠ depot p := by
    intro e; rw [e] at hi0; exact nxt_ne h _ hi0
  have hhi := h.hu_hi i0 hi0d
  have hgs : 0 ≤ ∑ i, g i := Finset.sum_nonneg (fun i _ => gnn i)
  have hg0 : ∑ i, g i = 0 := by omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => gnn i)).1 hg0
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := hall i (mem_univ _)
    simp only [hg, if_neg hi] at this
    omega
  · have : i = i0 := nxt_inj h (hi.trans hi0.symm)
    rw [this]; omega

private lemma u_nxt (h : Feasible p v) {i : Fin p.n} (hi : nxt h i ≠ depot p) :
    v.u (nxt h i) = v.u i + 1 := (tele h).1 i hi

private lemma u_last (h : Feasible p v) {i : Fin p.n} (hi : nxt h i = depot p) :
    v.u i = p.n := (tele h).2 i hi

private lemma closed_card (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
    (hcl : ∀ a ∈ S, nxt h a ∈ S) : p.n ≤ S.card := by
  obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S v.u hne
  have hD : depot p ∈ S := by
    by_contra hD
    have hk1 := hcl k hkS
    have hne' : nxt h k ≠ depot p := fun e => hD (e ▸ hk1)
    have := hkmax _ hk1
    rw [u_nxt h hne'] at this
    omega
  have hall : ∀ t : ℕ, t < p.n → ∃ a ∈ S, v.u a = (t : ℤ) + 1 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨depot p, hD, by rw [h.hu_depot]; simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨a, haS, hua⟩ := ih (by omega)
      have hna : nxt h a ≠ depot p := by
        intro e; have := u_last h e; omega
      refine ⟨nxt h a, hcl a haS, ?_⟩
      rw [u_nxt h hna, hua]; push_cast; ring
  have hsub : Finset.range p.n ⊆ S.image (fun a => (v.u a - 1).toNat) := by
    intro t ht
    rw [Finset.mem_range] at ht
    obtain ⟨a, haS, hua⟩ := hall t ht
    exact Finset.mem_image.2 ⟨a, haS, by rw [hua]; simp⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa using this

private lemma inner_sum (h : Feasible p v) (S : Finset (Fin p.n)) (a : Fin p.n) :
    ∑ b ∈ S.erase a, v.x a b = if nxt h a ∈ S then 1 else 0 := by
  simp_rw [x_eq h a]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_erase, nxt_ne h a]

private lemma dfj (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
    (hlt : S.card < p.n) : subSum p v S ≤ (S.card : ℤ) - 1 := by
  unfold subSum
  rw [Finset.sum_congr rfl (fun a _ => inner_sum h S a), Finset.sum_boole]
  have hss : S.filter (fun a => nxt h a ∈ S) ⊂ S := by
    refine Finset.filter_ssubset.2 ?_
    by_contra hall
    push_neg at hall
    have := closed_card h S hne hall
    omega
  have := Finset.card_lt_card hss
  have : ((S.filter (fun a => nxt h a ∈ S)).card : ℤ) < S.card := by exact_mod_cast this
  omega

private lemma sub_le (h : Feasible p v) (S : Finset (Fin p.n)) (k : ℕ) (hne : S.Nonempty)
    (hk : S.card ≤ k) (hkn : k < p.n) : subSum p v S ≤ (k : ℤ) - 1 := by
  have h1 := dfj h S hne (lt_of_le_of_lt hk hkn)
  have : (S.card : ℤ) ≤ k := by exact_mod_cast hk
  omega

private lemma no2 (h : Feasible p v) (i : Fin p.n) : nxt h (nxt h i) ≠ i := by
  intro e
  have hcl : ∀ a ∈ ({i, nxt h i} : Finset (Fin p.n)), nxt h a ∈ ({i, nxt h i} : Finset _) := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha ⊢
    rcases ha with rfl | rfl
    · right; rfl
    · left; exact e
  have := closed_card h _ ⟨i, by simp⟩ hcl
  have h2 : ({i, nxt h i} : Finset (Fin p.n)).card ≤ 2 := Finset.card_le_two
  have := p.hn
  omega

private noncomputable def prv (h : Feasible p v) (i : Fin p.n) : Fin p.n :=
  Function.surjInv (nxt_bij h).2 i

private lemma nxt_prv (h : Feasible p v) (i : Fin p.n) : nxt h (prv h i) = i :=
  Function.surjInv_eq (nxt_bij h).2 i

private lemma xr_eq' (h : Feasible p v) (i j : Fin p.n) :
    (v.x j i : ℝ) = if j = prv h i then 1 else 0 := by
  rw [xr_eq h j i]
  by_cases e : j = prv h i
  · rw [if_pos e, if_pos (by rw [e, nxt_prv])]
  · rw [if_neg e, if_neg]
    intro e2
    exact e (nxt_inj h (by rw [nxt_prv, ← e2]))

private lemma prv_ne (h : Feasible p v) (i : Fin p.n) : prv h i ≠ i := by
  intro e
  have := nxt_prv h i
  rw [e] at this
  exact nxt_ne h i this

private lemma nxt_ne_prv (h : Feasible p v) (i : Fin p.n) : nxt h i ≠ prv h i := by
  intro e
  have := no2 h (prv h i)
  rw [nxt_prv, ← e] at this
  exact this rfl

private lemma row_sum (h : Feasible p v) (i : Fin p.n) (g : Fin p.n → ℝ) :
    ∑ j ∈ univ.erase i, g j * (v.x i j : ℝ) = g (nxt h i) := by
  simp_rw [xr_eq h i, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [nxt_ne h i]

private lemma col_sum (h : Feasible p v) (i : Fin p.n) (g : Fin p.n → ℝ) :
    ∑ j ∈ univ.erase i, g j * (v.x j i : ℝ) = g (prv h i) := by
  simp_rw [xr_eq' h i, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [prv_ne h i]

private lemma obj_eq (h : Feasible p v) : obj p v = ∑ i, p.c i (nxt h i) := by
  unfold obj
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp_rw [xr_eq h i, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

private lemma obj_eq' (h : Feasible p v) : obj p v = ∑ i, p.c (prv h i) i := by
  rw [obj_eq h]
  refine Fintype.sum_bijective (nxt h) (nxt_bij h) _ _ (fun i => ?_)
  have : prv h (nxt h i) = i := nxt_inj h (nxt_prv h _)
  rw [this]

private lemma obj_cut (h : Feasible p v) :
    ∑ i : Fin p.n, ∑ j ∈ univ.erase i, p.c i j * (v.x i j : ℝ) = obj p v := by
  rw [obj_eq h]
  exact Finset.sum_congr rfl (fun i _ => row_sum h i (p.c i))

private lemma two_obj (h : Feasible p v) :
    ∑ i, (p.c i (nxt h i) + p.c (prv h i) i) = 2 * obj p v := by
  rw [Finset.sum_add_distrib, ← obj_eq h, ← obj_eq' h]; ring

private lemma x_one (h : Feasible p v) {i j : Fin p.n} (e : nxt h i = j) : v.x i j = 1 := by
  rw [x_eq h]; simp [e]

private lemma x_zero (h : Feasible p v) {i j : Fin p.n} (e : nxt h i ≠ j) : v.x i j = 0 := by
  rw [x_eq h]; simp [Ne.symm e]

end Tour

/-! ### Sorted lists -/

section Lists

private lemma sortL_pw {n : ℕ} (k : Fin n → ℝ) (l : List (Fin n)) :
    (l.insertionSort (fun a b => k a < k b ∨ (k a = k b ∧ a ≤ b))).Pairwise
      (fun a b => k a ≤ k b) := by
  classical
  haveI : IsTrans (Fin n) (fun a b => k a < k b ∨ (k a = k b ∧ a ≤ b)) := ⟨by
    intro a b c hab hbc
    rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · left; linarith
    · left; linarith
    · left; linarith
    · right; exact ⟨h1.trans h2, h1'.trans h2'⟩⟩
  haveI : Std.Total (fun a b : Fin n => k a < k b ∨ (k a = k b ∧ a ≤ b)) := ⟨by
    intro a b
    rcases lt_trichotomy (k a) (k b) with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_total a b with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inr (Or.inl h1)⟩
  refine (List.pairwise_insertionSort _ l).imp ?_
  intro a b hab
  rcases hab with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

private lemma outSorted_pw (p : Params) (i : Fin p.n) :
    (outSorted p i).Pairwise (fun a b => p.c i a ≤ p.c i b) := by
  unfold outSorted
  exact sortL_pw (p.c i) _

private lemma inSorted_pw (p : Params) (i : Fin p.n) :
    (inSorted p i).Pairwise (fun a b => p.c a i ≤ p.c b i) := by
  unfold inSorted
  exact sortL_pw (fun a => p.c a i) _

private lemma outSorted_mem (p : Params) (i j : Fin p.n) : j ∈ outSorted p i ↔ j ≠ i := by
  unfold outSorted
  rw [List.mem_insertionSort]
  simp

private lemma inSorted_mem (p : Params) (i j : Fin p.n) : j ∈ inSorted p i ↔ j ≠ i := by
  unfold inSorted
  rw [List.mem_insertionSort]
  simp

private lemma outSorted_len (p : Params) (i : Fin p.n) : 3 ≤ (outSorted p i).length := by
  unfold outSorted
  rw [List.length_insertionSort, Finset.length_toList, Finset.card_erase_of_mem (mem_univ _)]
  have := p.hn
  simp
  omega

private lemma inSorted_len (p : Params) (i : Fin p.n) : 3 ≤ (inSorted p i).length := by
  unfold inSorted
  rw [List.length_insertionSort, Finset.length_toList, Finset.card_erase_of_mem (mem_univ _)]
  have := p.hn
  simp
  omega

private lemma star2 {α : Type} [DecidableEq α] (k1 k2 : α → ℝ) (L1 L2 : List α)
    (h1 : L1.Pairwise (fun a b => k1 a ≤ k1 b)) (h2 : L2.Pairwise (fun a b => k2 a ≤ k2 b))
    (l1 : 3 ≤ L1.length) (l2 : 3 ≤ L2.length) (d s q : α) (hs : s ∈ L1) (hq : q ∈ L2)
    (hsq : s ≠ q) :
    (if L1.getD 0 d ≠ L2.getD 0 d then k1 (L1.getD 0 d) + k2 (L2.getD 0 d)
      else min (k1 (L1.getD 0 d) + k2 (L2.getD 1 d)) (k1 (L1.getD 1 d) + k2 (L2.getD 0 d)))
      ≤ k1 s + k2 q := by
  match L1, L2, h1, h2, l1, l2, hs, hq with
  | a1 :: b1 :: r1, a2 :: b2 :: r2, h1, h2, _, _, hs, hq =>
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    simp only [List.pairwise_cons, List.mem_cons] at h1 h2
    simp only [List.mem_cons] at hs hq
    have hs0 : k1 a1 ≤ k1 s := by
      rcases hs with e | e | e
      · rw [e]
      · rw [e]; exact h1.1 b1 (Or.inl rfl)
      · exact h1.1 s (Or.inr e)
    have hq0 : k2 a2 ≤ k2 q := by
      rcases hq with e | e | e
      · rw [e]
      · rw [e]; exact h2.1 b2 (Or.inl rfl)
      · exact h2.1 q (Or.inr e)
    split_ifs with hne
    · linarith
    · push_neg at hne
      by_cases hsa : s = a1
      · have hqa : q ≠ a2 := by rw [← hne, ← hsa]; exact Ne.symm hsq
        have hq1 : k2 b2 ≤ k2 q := by
          rcases hq with e | e | e
          · exact absurd e hqa
          · rw [e]
          · exact h2.2.1 q e
        rw [hsa]
        exact (min_le_left _ _).trans (by linarith)
      · have hs1 : k1 b1 ≤ k1 s := by
          rcases hs with e | e | e
          · exact absurd e hsa
          · rw [e]
          · exact h1.2.1 s e
        exact (min_le_right _ _).trans (by linarith)

private lemma first2 {α : Type} [DecidableEq α] (k : α → ℝ) (L : List α)
    (hL : L.Pairwise (fun a b => k a ≤ k b)) (h2 : 2 ≤ L.length) (d s q : α) (hq : q ∈ L)
    (hsq : s ≠ q) :
    (if s ≠ L.getD 0 d then k (L.getD 0 d) else k (L.getD 1 d)) ≤ k q := by
  match L, hL, h2, hq with
  | a :: b :: r, hL, _, hq =>
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    simp only [List.pairwise_cons, List.mem_cons] at hL
    simp only [List.mem_cons] at hq
    split_ifs with hne
    · rcases hq with e | e | e
      · rw [e]
      · rw [e]; exact hL.1 b (Or.inl rfl)
      · exact hL.1 q (Or.inr e)
    · push_neg at hne
      have hqa : q ≠ a := by rw [← hne]; exact Ne.symm hsq
      rcases hq with e | e | e
      · exact absurd e hqa
      · rw [e]
      · exact hL.2.1 q e

private lemma Bi_le {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n) :
    Bi p i ≤ p.c i (nxt h i) + p.c (prv h i) i := by
  unfold Bi outN inN
  exact star2 (p.c i) (fun j => p.c j i) (outSorted p i) (inSorted p i) (outSorted_pw p i)
    (inSorted_pw p i) (outSorted_len p i) (inSorted_len p i) i (nxt h i) (prv h i)
    ((outSorted_mem p i _).2 (nxt_ne h i)) ((inSorted_mem p i _).2 (prv_ne h i)) (nxt_ne_prv h i)

end Lists

/-! ### Prim: its weight is at most that of the tour's path on the off-depot cities -/

section Prim

variable {p : Params}

private def offD (p : Params) : Finset (Fin p.n) := Finset.univ.erase (depot p)

private lemma mem_offD {i : Fin p.n} : i ∈ offD p ↔ i ≠ depot p := by simp [offD]

private lemma card_offD (p : Params) : (offD p).card = p.n - 1 := by simp [offD]

private lemma node2_ne : node2 p ≠ depot p := by
  intro e
  have := congrArg Fin.val e
  simp [node2, depot] at this

private lemma wMin_comm (a b : Fin p.n) : wMin p a b = wMin p b a := min_comm _ _

private def PInv (s : Finset (Fin p.n) × (Fin p.n → ℝ) × ℝ) (A : Finset (Fin p.n)) : Prop :=
  s.1 = A ∧ A ⊆ offD p ∧ node2 p ∈ A ∧
  ∀ k ∈ offD p, k ∉ A → (∃ j ∈ A, s.2.1 k = wMin p j k) ∧ ∀ j ∈ A, s.2.1 k ≤ wMin p j k

open Classical in
private lemma primStep_spec (s : Finset (Fin p.n) × (Fin p.n → ℝ) × ℝ)
    (hne : (Finset.univ.filter (fun j : Fin p.n => j ≠ depot p ∧ j ∉ s.1)).Nonempty) :
    ∃ um, um ≠ depot p ∧ um ∉ s.1 ∧ (∀ x, x ≠ depot p → x ∉ s.1 → s.2.1 um ≤ s.2.1 x) ∧
      primStep p s = (insert um s.1,
        fun j => if j ∉ insert um s.1 ∧ j ≠ depot p then min (s.2.1 j) (wMin p um j) else s.2.1 j,
        s.2.2 + s.2.1 um) := by
  have hspec := (Finset.exists_min_image
    (Finset.univ.filter (fun j : Fin p.n => j ≠ depot p ∧ j ∉ s.1)) s.2.1 hne).choose_spec
  obtain ⟨hmem, hmin⟩ := hspec
  refine ⟨(Finset.exists_min_image
    (Finset.univ.filter (fun j : Fin p.n => j ≠ depot p ∧ j ∉ s.1)) s.2.1 hne).choose,
    (Finset.mem_filter.1 hmem).2.1, (Finset.mem_filter.1 hmem).2.2,
    fun x hx1 hx2 => hmin x (by simp [hx1, hx2]), ?_⟩
  unfold primStep
  rw [dif_pos hne]

private lemma prim_step (s : Finset (Fin p.n) × (Fin p.n → ℝ) × ℝ) (A : Finset (Fin p.n))
    (hI : PInv s A) (hne : ∃ k ∈ offD p, k ∉ A) :
    ∃ v ∈ offD p, v ∉ A ∧ PInv (primStep p s) (insert v A) ∧
      ∃ μ : ℝ, (primStep p s).2.2 = s.2.2 + μ ∧
        ∀ y ∈ offD p, y ∉ A → ∀ z ∈ A, μ ≤ wMin p z y := by
  classical
  obtain ⟨htree, hsub, hsec, hpar⟩ := hI
  obtain ⟨k0, hk0, hk0A⟩ := hne
  have hne' : (Finset.univ.filter (fun j : Fin p.n => j ≠ depot p ∧ j ∉ s.1)).Nonempty :=
    ⟨k0, by simp [mem_offD.1 hk0, htree, hk0A]⟩
  obtain ⟨um, hd, ht, hmin, hst⟩ := primStep_spec s hne'
  rw [htree] at ht hmin
  have hvo : um ∈ offD p := mem_offD.2 hd
  refine ⟨um, hvo, ht, ?_, s.2.1 um, by rw [hst], ?_⟩
  · rw [hst]
    refine ⟨by simp [htree], Finset.insert_subset hvo hsub, Finset.mem_insert_of_mem hsec, ?_⟩
    intro k hk hkA
    have hkA' : k ∉ A := fun e => hkA (Finset.mem_insert_of_mem e)
    have hcond : k ∉ insert um s.1 ∧ k ≠ depot p :=
      ⟨by rw [htree]; exact hkA, mem_offD.1 hk⟩
    obtain ⟨⟨j, hjA, hj⟩, hall⟩ := hpar k hk hkA'
    simp only [if_pos hcond]
    constructor
    · by_cases hc : s.2.1 k ≤ wMin p um k
      · exact ⟨j, Finset.mem_insert_of_mem hjA, by rw [min_eq_left hc]; exact hj⟩
      · exact ⟨um, Finset.mem_insert_self _ _, min_eq_right (not_le.1 hc).le⟩
    · intro j' hj'
      rcases Finset.mem_insert.1 hj' with rfl | hj'
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hall j' hj')
  · intro y hy hyA z hz
    obtain ⟨-, hall⟩ := hpar y hy hyA
    exact (hmin y (mem_offD.1 hy) hyA).trans (hall z hz)

private lemma prim_init : PInv (primInit p) {node2 p} := by
  refine ⟨rfl, ?_, Finset.mem_singleton_self _, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.1 hx]
    exact mem_offD.2 node2_ne
  · intro k hk hkA
    refine ⟨⟨node2 p, Finset.mem_singleton_self _, rfl⟩, ?_⟩
    intro j hj
    rw [Finset.mem_singleton.1 hj]
    exact le_rfl

private def Redge (g : Fin p.n → Fin p.n) (J : Finset (Fin p.n)) (a b : Fin p.n) : Prop :=
  ∃ i ∈ J, (a = i ∧ b = g i) ∨ (b = i ∧ a = g i)

private lemma Redge_symm (g : Fin p.n → Fin p.n) (J : Finset (Fin p.n)) :
    Symmetric (Redge g J) := fun _ _ ⟨i, hi, hh⟩ => ⟨i, hi, hh.symm⟩

private lemma first_entry (g : Fin p.n → Fin p.n) (J A : Finset (Fin p.n)) {k a : Fin p.n}
    (hk : Relation.ReflTransGen (Redge g J) k a) (ha : a ∈ A) :
    k ∈ A ∨ ∃ y z i0, y ∉ A ∧ z ∈ A ∧
      Relation.ReflTransGen (fun a b => a ∉ A ∧ b ∉ A ∧ Redge g J a b) k y ∧ i0 ∈ J ∧
      ((y = i0 ∧ z = g i0) ∨ (z = i0 ∧ y = g i0)) := by
  induction hk using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl ha
  | head hac hcb ih =>
    rename_i a' c
    by_cases haA : a' ∈ A
    · exact Or.inl haA
    · right
      by_cases hcA : c ∈ A
      · obtain ⟨i, hi, hh⟩ := hac
        refine ⟨a', c, i, haA, hcA, Relation.ReflTransGen.refl, hi, ?_⟩
        rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      · rcases ih with h | ⟨y, z, i0, hy, hz, hp, hi0, he⟩
        · exact absurd h hcA
        · exact ⟨y, z, i0, hy, hz, Relation.ReflTransGen.head ⟨haA, hcA, hac⟩ hp, hi0, he⟩

private lemma reroute (g : Fin p.n → Fin p.n) (J A : Finset (Fin p.n)) {v y z i0 : Fin p.n}
    (hy : y ∉ A) (hz : z ∈ A) (he : (y = i0 ∧ z = g i0) ∨ (z = i0 ∧ y = g i0))
    (hp : Relation.ReflTransGen (fun a b => a ∉ A ∧ b ∉ A ∧ Redge g J a b) v y)
    {k a : Fin p.n} (hk : Relation.ReflTransGen (Redge g J) k a) (ha : a ∈ A) :
    ∃ a' ∈ insert v A, Relation.ReflTransGen (Redge g (J.erase i0)) k a' := by
  have hmono : ∀ a b, (a ∉ A ∧ b ∉ A ∧ Redge g J a b) → Redge g (J.erase i0) a b := by
    rintro a b ⟨haA, hbA, i, hi, hh⟩
    refine ⟨i, Finset.mem_erase.2 ⟨?_, hi⟩, hh⟩
    intro hii
    subst hii
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hbA (by rw [h2, ← h4]; exact hz)
    · exact haA (by rw [h1, ← h3]; exact hz)
    · exact haA (by rw [h2, ← h4]; exact hz)
    · exact hbA (by rw [h1, ← h3]; exact hz)
  have hsymm : Symmetric (fun a b => a ∉ A ∧ b ∉ A ∧ Redge g J a b) :=
    fun a b ⟨h1, h2, h3⟩ => ⟨h2, h1, Redge_symm g J h3⟩
  have hpy : Relation.ReflTransGen (Redge g (J.erase i0)) y v :=
    Relation.ReflTransGen.mono hmono (Relation.ReflTransGen.symmetric hsymm hp)
  induction hk using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨a, Finset.mem_insert_of_mem ha, Relation.ReflTransGen.refl⟩
  | head hac hcb ih =>
    rename_i a1 c
    obtain ⟨a', ha', hca'⟩ := ih
    obtain ⟨i, hi, hh⟩ := hac
    by_cases hii : i = i0
    · subst hii
      have hay : a1 = y ∨ a1 = z := by
        rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          first
          | exact Or.inl (h1.trans h3.symm)
          | exact Or.inr (h1.trans h3.symm)
          | exact Or.inr (h2.trans h4.symm)
          | exact Or.inl (h2.trans h4.symm)
      rcases hay with h | h
      · exact ⟨v, Finset.mem_insert_self _ _, h ▸ hpy⟩
      · exact ⟨a1, Finset.mem_insert_of_mem (h ▸ hz), Relation.ReflTransGen.refl⟩
    · exact ⟨a', ha', Relation.ReflTransGen.head ⟨i, Finset.mem_erase.2 ⟨hii, hi⟩, hh⟩ hca'⟩

private lemma exchange (g : Fin p.n → Fin p.n) (A J : Finset (Fin p.n))
    {v : Fin p.n} {μ : ℝ} (hJ : J ⊆ offD p) (hg : ∀ i ∈ J, g i ∈ offD p)
    (hvo : v ∈ offD p) (hvA : v ∉ A)
    (hμ : ∀ y ∈ offD p, y ∉ A → ∀ z ∈ A, μ ≤ wMin p z y)
    (hreach : ∀ k ∈ offD p, ∃ a ∈ A, Relation.ReflTransGen (Redge g J) k a) :
    ∃ i0 ∈ J, μ ≤ wMin p i0 (g i0) ∧
      ∀ k ∈ offD p, ∃ a ∈ insert v A, Relation.ReflTransGen (Redge g (J.erase i0)) k a := by
  obtain ⟨a, haA, hva⟩ := hreach v hvo
  rcases first_entry g J A hva haA with h | ⟨y, z, i0, hy, hz, hp, hi0, he⟩
  · exact absurd h hvA
  · have hyo : y ∈ offD p := by
      rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1 ▸ hJ hi0
      · exact h2 ▸ hg i0 hi0
    refine ⟨i0, hi0, ?_, ?_⟩
    · have := hμ y hyo hy z hz
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h2, ← h1, wMin_comm]; exact this
      · rw [← h2, ← h1]; exact this
    · intro k hk
      obtain ⟨a, haA, hka⟩ := hreach k hk
      exact reroute g J A hy hz he hp hka haA

private lemma prim_bound (g : Fin p.n → Fin p.n) :
    ∀ (r : ℕ) (s : Finset (Fin p.n) × (Fin p.n → ℝ) × ℝ) (A J : Finset (Fin p.n)), PInv s A →
      (offD p \ A).card = r → J.card ≤ r → J ⊆ offD p → (∀ i ∈ J, g i ∈ offD p) →
      (∀ k ∈ offD p, ∃ a ∈ A, Relation.ReflTransGen (Redge g J) k a) →
      ((primStep p)^[r] s).2.2 ≤ s.2.2 + ∑ i ∈ J, wMin p i (g i) := by
  intro r
  induction r with
  | zero =>
    intro s A J hI hr hJc hJ hg hreach
    have : J = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this
    simp
  | succ r ih =>
    intro s A J hI hr hJc hJ hg hreach
    have hne : ∃ k ∈ offD p, k ∉ A := by
      by_contra hcon
      push_neg at hcon
      have : offD p \ A = ∅ := by
        ext k
        simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
        exact hcon k
      rw [this] at hr
      simp at hr
    obtain ⟨v, hvo, hvA, hI', μ, hmst, hμ⟩ := prim_step s A hI hne
    obtain ⟨i0, hi0, hle, hreach'⟩ := exchange g A J hJ hg hvo hvA hμ hreach
    have hcard : (offD p \ insert v A).card = r := by
      have : offD p \ insert v A = (offD p \ A).erase v := by
        ext k
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      rw [this, Finset.card_erase_of_mem (by simp [hvo, hvA])]
      omega
    have := ih (primStep p s) (insert v A) (J.erase i0) hI' hcard
      (by rw [Finset.card_erase_of_mem hi0]; omega) ((Finset.erase_subset _ _).trans hJ)
      (fun i hi => hg i (Finset.mem_of_mem_erase hi)) hreach'
    rw [Function.iterate_succ_apply]
    have hs := Finset.add_sum_erase J (fun i => wMin p i (g i)) hi0
    simp only at hs
    linarith

variable {v : Vars p}

private lemma reach_tour (h : Feasible p v) :
    ∀ k ∈ offD p, Relation.ReflTransGen (Redge (nxt h) ((offD p).erase (prv h (depot p))))
      k (node2 p) := by
  set J := (offD p).erase (prv h (depot p)) with hJ
  have hr0 : nxt h (depot p) ∈ offD p := mem_offD.2 (nxt_ne h _)
  have key : ∀ t : ℕ, ∀ k ∈ offD p, (v.u k).toNat = t →
      Relation.ReflTransGen (Redge (nxt h) J) k (nxt h (depot p)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro k hk ht
      have hkd := mem_offD.1 hk
      set q := prv h k with hq
      have hqk : nxt h q = k := nxt_prv h k
      by_cases hqd : q = depot p
      · rw [hqd] at hqk
        rw [← hqk]
      · have hqo : q ∈ offD p := mem_offD.2 hqd
        have hu := u_nxt h (i := q) (by rw [hqk]; exact hkd)
        rw [hqk] at hu
        have hlo := h.hu_lo q hqd
        have hqJ : q ∈ J := by
          rw [hJ, Finset.mem_erase]
          refine ⟨?_, hqo⟩
          intro e
          rw [e, nxt_prv] at hqk
          exact hkd hqk.symm
        have hstep : Redge (nxt h) J k q := ⟨q, hqJ, Or.inr ⟨rfl, hqk.symm⟩⟩
        refine Relation.ReflTransGen.head hstep (ih (v.u q).toNat ?_ q hqo rfl)
        omega
  intro k hk
  have h1 := key _ k hk rfl
  have h2 := key _ (node2 p) (mem_offD.2 node2_ne) rfl
  exact h1.trans (Relation.ReflTransGen.symmetric (Redge_symm _ _) h2)

private lemma mst_le (h : Feasible p v) :
    mstW p ≤ ∑ i ∈ (offD p).erase (prv h (depot p)), wMin p i (nxt h i) := by
  have hn := p.hn
  have hnode : node2 p ∈ offD p := mem_offD.2 node2_ne
  have hpd : prv h (depot p) ∈ offD p := mem_offD.2 (prv_ne h _)
  have hcardA : (offD p \ {node2 p}).card = p.n - 2 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hnode, card_offD]
    omega
  have hcardJ : ((offD p).erase (prv h (depot p))).card = p.n - 2 := by
    rw [Finset.card_erase_of_mem hpd, card_offD]
    omega
  have := prim_bound (nxt h) (p.n - 2) (primInit p) {node2 p} ((offD p).erase (prv h (depot p)))
    prim_init hcardA hcardJ.le (Finset.erase_subset _ _)
    (by
      intro i hi
      rw [Finset.mem_erase] at hi
      refine mem_offD.2 (fun e => hi.1 (nxt_inj h (e.trans (nxt_prv h _).symm))))
    (by
      intro k hk
      exact ⟨node2 p, Finset.mem_singleton_self _, reach_tour h k hk⟩)
  unfold mstW
  simpa [primInit] using this

end Prim

/-! ### The global bound -/

section Global

variable {p : Params} {v : Vars p}

private lemma tree_le (h : Feasible p v) : mstW p + Bi p (depot p) ≤ obj p v := by
  have hm := mst_le h
  set D := depot p
  have h1 := Bi_le h D
  have h3 : ∑ i ∈ (offD p).erase (prv h D), wMin p i (nxt h i) ≤
      ∑ i ∈ (offD p).erase (prv h D), p.c i (nxt h i) :=
    Finset.sum_le_sum (fun i _ => min_le_left _ _)
  have hsplit : obj p v = p.c D (nxt h D) +
      (p.c (prv h D) D + ∑ i ∈ (offD p).erase (prv h D), p.c i (nxt h i)) := by
    rw [obj_eq h, ← Finset.add_sum_erase univ _ (mem_univ D),
      ← Finset.add_sum_erase (univ.erase D) _ (mem_erase.2 ⟨prv_ne h D, mem_univ _⟩),
      nxt_prv]
    rfl
  linarith

private lemma lowerB_le (h : Feasible p v) : lowerB p ≤ obj p v := by
  unfold lowerB
  refine max_le (max_le (max_le ?_ ?_) ?_) (tree_le h)
  · have : ∑ i, Bi p i ≤ ∑ i, (p.c i (nxt h i) + p.c (prv h i) i) :=
      Finset.sum_le_sum (fun i _ => Bi_le h i)
    rw [two_obj h] at this
    linarith
  · rw [obj_eq h]
    refine Finset.sum_le_sum (fun i _ => ?_)
    unfold outN
    have := (outSorted_pw p i)
    have hm : nxt h i ∈ outSorted p i := (outSorted_mem p i _).2 (nxt_ne h i)
    match hL : outSorted p i, this, hm, outSorted_len p i with
    | a :: r, hpw, hm, _ =>
      simp only [List.getD_cons_zero]
      simp only [List.pairwise_cons, List.mem_cons] at hpw hm
      rcases hm with e | e
      · rw [e]
      · exact hpw.1 _ e
  · rw [obj_eq' h]
    refine Finset.sum_le_sum (fun i _ => ?_)
    unfold inN
    have := (inSorted_pw p i)
    have hm : prv h i ∈ inSorted p i := (inSorted_mem p i _).2 (prv_ne h i)
    match hL : inSorted p i, this, hm, inSorted_len p i with
    | a :: r, hpw, hm, _ =>
      simp only [List.getD_cons_zero]
      simp only [List.pairwise_cons, List.mem_cons] at hpw hm
      rcases hm with e | e
      · rw [e]
      · exact hpw.1 _ e

private lemma depot_cuts (h : Feasible p v) (i : Fin p.n) (hi : i ≠ depot p) :
    v.u i + ((p.n : ℤ) - 2) * v.x (depot p) i ≤ (p.n : ℤ) ∧
    v.u i + v.x (depot p) i ≥ 3 ∧
    v.u i - ((p.n : ℤ) - 2) * v.x i (depot p) ≥ 2 ∧
    v.u i - v.x i (depot p) ≤ (p.n : ℤ) - 1 := by
  have hn := p.hn
  have hD2 : v.u (nxt h (depot p)) = 2 := by
    have := u_nxt h (i := depot p) (nxt_ne h _)
    rw [h.hu_depot] at this; omega
  have hlo := h.hu_lo i hi
  have hhi := h.hu_hi i hi
  have f1 : i = nxt h (depot p) → v.u i = 2 := fun e => by rw [e]; exact hD2
  have f2 : nxt h i = depot p → v.u i = p.n := fun e => u_last h e
  have f3 : nxt h i ≠ depot p → v.u (nxt h i) = v.u i + 1 ∧ v.u (nxt h i) ≤ p.n :=
    fun e => ⟨u_nxt h e, h.hu_hi _ e⟩
  have f4 : i ≠ nxt h (depot p) → 3 ≤ v.u i := by
    intro e
    have hq : prv h i ≠ depot p := by
      intro e2
      apply e
      have := nxt_prv h i
      rw [e2] at this
      exact this.symm
    have := u_nxt h (i := prv h i) (by rw [nxt_prv]; exact hi)
    rw [nxt_prv] at this
    have := h.hu_lo _ hq
    omega
  by_cases h1 : i = nxt h (depot p) <;> by_cases h2 : nxt h i = depot p
  · exfalso
    have := f1 h1
    have := f2 h2
    omega
  · rw [x_one h h1.symm, x_zero h h2]
    have := f1 h1
    have := f3 h2
    omega
  · rw [x_zero h (fun e => h1 e.symm), x_one h h2]
    have := f2 h2
    have := f4 h1
    omega
  · rw [x_zero h (fun e => h1 e.symm), x_zero h h2]
    have := f3 h2
    have := f4 h1
    omega

private lemma dl_cut (h : Feasible p v) (i j : Fin p.n) (hi : i ≠ depot p) (hj : j ≠ depot p)
    (hij : i ≠ j) :
    v.u i - v.u j + (p.n : ℤ) * v.x i j + ((p.n : ℤ) - 2) * v.x j i ≤ (p.n : ℤ) - 1 ∧
    v.u j - v.u i + (p.n : ℤ) * v.x j i + ((p.n : ℤ) - 2) * v.x i j ≤ (p.n : ℤ) - 1 := by
  have hn := p.hn
  have hi1 := h.hu_lo i hi
  have hi2 := h.hu_hi i hi
  have hj1 := h.hu_lo j hj
  have hj2 := h.hu_hi j hj
  by_cases h1 : nxt h i = j
  · have hn2 : nxt h j ≠ i := by rw [← h1]; exact no2 h i
    have hu : v.u j = v.u i + 1 := by rw [← h1]; exact u_nxt h (by rw [h1]; exact hj)
    rw [x_one h h1, x_zero h hn2]
    omega
  · by_cases h2 : nxt h j = i
    · have hu : v.u i = v.u j + 1 := by rw [← h2]; exact u_nxt h (by rw [h2]; exact hi)
      rw [x_one h h2, x_zero h h1]
      omega
    · rw [x_zero h h1, x_zero h h2]
      omega

private lemma two_cyc (h : Feasible p v) (i j : Fin p.n) : v.x i j + v.x j i ≤ 1 := by
  by_cases h1 : nxt h i = j
  · have hn2 : nxt h j ≠ i := by rw [← h1]; exact no2 h i
    rw [x_one h h1, x_zero h hn2]; norm_num
  · rw [x_zero h h1]
    rcases h.hx_bin j i with e | e <;> rw [e] <;> norm_num

end Global

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  change Feasible p v at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ge_iff_le, obj_cut h]
    exact lowerB_le h
  · intro i
    rw [row_sum h i (p.c i), col_sum h i (fun j => p.c j i)]
    exact Bi_le h i
  · intro i
    rw [col_sum h i (fun j => p.c j i),
      row_sum h i (fun j => if j ≠ inN p i 0 then p.c (inN p i 0) i else p.c (inN p i 1) i)]
    unfold inN
    exact first2 (fun j => p.c j i) (inSorted p i) (inSorted_pw p i)
      (by have := inSorted_len p i; omega) i (nxt h i) (prv h i)
      ((inSorted_mem p i _).2 (prv_ne h i)) (nxt_ne_prv h i)
  · intro i
    rw [row_sum h i (p.c i),
      col_sum h i (fun j => if j ≠ outN p i 0 then p.c i (outN p i 0) else p.c i (outN p i 1))]
    unfold outN
    exact first2 (p.c i) (outSorted p i) (outSorted_pw p i)
      (by have := outSorted_len p i; omega) i (prv h i) (nxt h i)
      ((outSorted_mem p i _).2 (nxt_ne h i)) (nxt_ne_prv h i).symm
  · intro i hi
    exact depot_cuts h i hi
  · intro hn i a b _ _
    have := sub_le h {i, ((outSorted p i).take 4).getD a i, ((outSorted p i).take 4).getD b i} 3
      ⟨i, by simp⟩ Finset.card_le_three (by omega)
    exact le_trans this (by norm_num)
  · intro hn i
    have := sub_le h (i :: (outSorted p i).take 3).toFinset 4 ⟨i, by simp⟩
      ((List.toFinset_card_le _).trans (by rw [List.length_cons, List.length_take]; omega))
      (by omega)
    exact le_trans this (by norm_num)
  · intro hn i
    have := sub_le h (i :: (outSorted p i).take 4).toFinset 5 ⟨i, by simp⟩
      ((List.toFinset_card_le _).trans (by rw [List.length_cons, List.length_take]; omega))
      (by omega)
    exact le_trans this (by norm_num)
  · intro i hi j hj hjd
    have hji : j ≠ i := (outSorted_mem p i j).1 (List.mem_of_mem_take hj)
    exact dl_cut h i j hi hjd hji.symm
  · intro i j _ _
    exact two_cyc h i j

end EvoCut.Tsp.CutProof
