/- LIBRARY LABELS
name:       cwlp_muse-spark-1.3-contributor_murene_20261111_110513_sonnet_agent
claim:      valid
problem:    cwlp
python:     cwlp_muse-spark-1.3-contributor_murene_20261111_110513_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Intersection keeps Parent-1's proven core — infeasible-arc fixing, aggregated knapsack u*y>=D, sorted-capacity prefix bound L lifted by global-large count Q and greedy-cardinality bound Lcard, per-warehouse large clique d>u[j]/2 sum<=y and smallest-first Kmax[j] cardinality sum<=K*y, and sparse cheapest-arc linking lifted to maximal want-internal cliques — and adds Parent-2's complementary free st...
families:   fixing x = 0; strong linking; minimum number of warehouses; conflict clique; customers per warehouse
labels:     arc fixing by capacity (x_ij = 0 when d_i > u_j); strong linking x <= y; cardinality lower bound on open warehouses (sum y >= Lf); clique packing cuts on large customers per warehouse (sum x <= y); pair conflict constraints x_ij + x_kj <= y_j; per-warehouse customer-count bounds (sum x <= Kmax * y)
techniques: a binary x_ij = 1 forces y_j = 1 because the demand d_i > 0 would otherwise exceed capacity 0; demand greater than capacity forces x_ij = 0 via a single-term lower bound on the capacity sum; customers assigned to an open warehouse have total demand at most u_j, and the subset count is bounded by n; pairwise-incompatible customers (d_a + d_b > u_j) allow at most one in a warehouse, so the clique sum is at most y_j; if every customer in S satisfies u < k*d_i and the demand sum is at most u, then |S| < k; greedy count of the smallest demands bounds the number of customers any feasible subset can hold (Kmax), proved by a list exchange/induction argument on sorted lists; each customer is assigned to some warehouse, so the customer set is covered by the open warehouses' assigned sets and T.card <= sum over open j of the assigned count; greedy prefix loop over capacities sorted in decreasing order: the open warehouses must cover Dtot, so the number of open warehouses is at least Lpref, via an exchange argument on subperm lists
summary:    The cut combines arc fixing, strong linking, per-arc clique constraints, and a lower bound Lf on the number of open warehouses (the max of Lpref, Q, Lcard, and the T3/T4 counts). The proof shows each family is valid for every feasible binary point: it reduces each family to the capacity constraint and the assignment equalities, then proves the bound on open warehouses by covering arguments and greedy-loop exchange lemmas on sorted lists.
lines:      662 (proof part 507)
prover:     sonnet agent   source: cwlp_muse-spark-1.3-contributor_murene_20261111_110513_sonnet_agent   added: 2026-12-01
lemmas:
  def natLoop (target : ℕ) : ℕ → ℕ → List ℕ → ℕ × ℕ
  def largeDef (p : Params) (j : Fin p.nJ) : Prop
  def card1 (p : Params) (j : Fin p.nJ) : Prop := 0 < p.u j ∧ Kmax p j = 1
  def Cut (p : Params) (v : Vars p) : Prop
  lemma x_nn (p : Params) (v : Vars p) (h : Feasible p v) (i j) : (0:ℝ) ≤ (v.x i j : ℝ)
  lemma x_le_y (p : Params) (v : Vars p) (h : Feasible p v) (i j) : v.x i j ≤ v.y j
  lemma fix_x (p : Params) (v : Vars p) (h : Feasible p v) (i j) (hd : p.u j < p.d i)
  lemma exch {α : Type*} (a : α) (rest M : List α) (hM : M.Subperm (a :: rest)) (hne : M ≠ [])
  lemma count_bound (p : Params) (v : Vars p) (h : Feasible p v) (T : Finset (Fin p.nI))
  lemma few_bound (p : Params) (u : ℝ) (hu : 0 ≤ u) (k : ℕ) (hk : 0 < k)
  lemma pair_bound (p : Params) (j : Fin p.nJ) (T : Finset (Fin p.nI))
  lemma pref_ge (cap : ℝ) : ∀ (L : List ℝ) (s : ℝ) (M : List ℝ), L.Pairwise (· ≤ ·) →
  lemma kmax_bound (p : Params) (j : Fin p.nJ) (S : Finset (Fin p.nI))
  def openSet (p : Params) (v : Vars p) : Finset (Fin p.nJ)
  lemma mem_openSet (p : Params) (v : Vars p) (j : Fin p.nJ)
  lemma sum_y_eq (p : Params) (v : Vars p) (h : Feasible p v)
  lemma sum_uy_eq (p : Params) (v : Vars p) (h : Feasible p v)
  lemma dtot_le (p : Params) (v : Vars p) (h : Feasible p v)
  lemma exists_one (p : Params) (v : Vars p) (h : Feasible p v) (i : Fin p.nI)
  lemma sum_d_le (p : Params) (v : Vars p) (h : Feasible p v) (j : Fin p.nJ)
  lemma cover_sum (p : Params) (v : Vars p) (h : Feasible p v) (T : Finset (Fin p.nI))
  lemma cover_bound (p : Params) (v : Vars p) (h : Feasible p v) (T : Finset (Fin p.nI))
  lemma le_umax (p : Params) (j : Fin p.nJ) : p.u j ≤ umax p
  lemma pref_loop_le (D : ℝ) : ∀ (L : List ℝ) (s : ℝ) (n : ℕ) (M : List ℝ),
  lemma nat_loop_le (target : ℕ) : ∀ (L : List ℕ) (a n : ℕ) (M : List ℕ),
  lemma lpref_le (p : Params) (v : Vars p) (h : Feasible p v)
  lemma posSet_eq (p : Params) : posSet p = Finset.univ
  lemma lcard_le (p : Params) (v : Vars p) (h : Feasible p v)
  lemma cnt_le (p : Params) (v : Vars p) (h : Feasible p v) (T : Finset (Fin p.nI))
  lemma lf_le (p : Params) (v : Vars p) (h : Feasible p v)
  lemma mem_clique (p : Params) (i a : Fin p.nI) (j : Fin p.nJ)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Cwlp

open BigOperators Finset

namespace EvoCut.Cwlp.CutProof

/-- Capacities sorted in decreasing order (Python `us`). -/
noncomputable def usSorted (p : Params) : List ℝ :=
  List.insertionSort (fun a b : ℝ => b ≤ a) (List.ofFn p.u)

/-- Total demand `Dtot`. -/
noncomputable def Dtot (p : Params) : ℝ := ∑ i : Fin p.nI, p.d i

/-- The loop `for v in us: if s >= D: break; s += v; n += 1`, returning `(s, n)`. -/
noncomputable def prefLoop (D : ℝ) : ℝ → ℕ → List ℝ → ℝ × ℕ
  | s, n, [] => (s, n)
  | s, n, v :: vs => if s ≥ D then (s, n) else prefLoop D (s + v) (n + 1) vs

/-- `Lpref`: number of largest capacities taken by the loop. -/
noncomputable def Lpref (p : Params) : ℕ := (prefLoop (Dtot p) 0 0 (usSorted p)).2

/-- `total`: sum of capacities accumulated by the loop. -/
noncomputable def totalCap (p : Params) : ℝ := (prefLoop (Dtot p) 0 0 (usSorted p)).1

/-- `umax`: the largest capacity (0 if there is no warehouse). -/
noncomputable def umax (p : Params) : ℝ := (usSorted p).headD 0

/-- `pos`: customers with positive demand. -/
noncomputable def posSet (p : Params) : Finset (Fin p.nI) :=
  univ.filter (fun i => 0 < p.d i)

/-- `lst` for warehouse `j` as a finset: positive demand customers with `d <= u j`. -/
noncomputable def lstFin (p : Params) (j : Fin p.nJ) : Finset (Fin p.nI) :=
  univ.filter (fun i => 0 < p.d i ∧ p.d i ≤ p.u j)

/-- Demands of `lst` for warehouse `j`, sorted ascending. -/
noncomputable def lstAsc (p : Params) (j : Fin p.nJ) : List ℝ :=
  List.insertionSort (fun a b : ℝ => a ≤ b)
    (((List.finRange p.nI).filter
      (fun i => decide (0 < p.d i ∧ p.d i ≤ p.u j))).map p.d)

/-- Greedy count of the smallest demands fitting in capacity `cap` (stops at the first failure). -/
noncomputable def greedyCount (cap : ℝ) : ℝ → List ℝ → ℕ
  | _, [] => 0
  | cum, a :: as => if cum + a ≤ cap then 1 + greedyCount cap (cum + a) as else 0

/-- `Kmax_by_j[j]`. -/
noncomputable def Kmax (p : Params) (j : Fin p.nJ) : ℕ :=
  greedyCount (p.u j) 0 (lstAsc p j)

/-- `Kvals`: the `Kmax` values of warehouses with `u > 0`, sorted decreasing. -/
noncomputable def Kvals (p : Params) : List ℕ :=
  List.insertionSort (fun a b : ℕ => b ≤ a)
    (((List.finRange p.nJ).filter (fun j => decide (0 < p.u j))).map (Kmax p))

/-- The loop `for v in Kvals: if acc >= target: break; acc += v; n += 1`, returning `(acc, n)`. -/
def natLoop (target : ℕ) : ℕ → ℕ → List ℕ → ℕ × ℕ
  | a, n, [] => (a, n)
  | a, n, v :: vs => if a ≥ target then (a, n) else natLoop target (a + v) (n + 1) vs

/-- `Lcard`: cardinality bound on open warehouses (0 if `Kvals` cannot cover `pos`). -/
noncomputable def Lcard (p : Params) : ℕ :=
  if (natLoop (posSet p).card 0 0 (Kvals p)).1 < (posSet p).card then 0
  else (natLoop (posSet p).card 0 0 (Kvals p)).2

/-- `Q`: number of customers with `umax/2 < d <= umax`. -/
noncomputable def Qcnt (p : Params) : ℕ :=
  ((posSet p).filter (fun i => p.d i ≤ umax p ∧ umax p < 2 * p.d i)).card

/-- `T3`. -/
noncomputable def T3set (p : Params) : Finset (Fin p.nI) :=
  (posSet p).filter (fun i => 0 < umax p ∧ p.d i ≤ umax p ∧ umax p < 3 * p.d i)

/-- `T4`. -/
noncomputable def T4set (p : Params) : Finset (Fin p.nI) :=
  (posSet p).filter (fun i => 0 < umax p ∧ p.d i ≤ umax p ∧ umax p < 4 * p.d i)

/-- `Lf`: maximum of `Lpref`, `Q`, `Lcard`, `Lt3`, `Lt4`. -/
noncomputable def Lf (p : Params) : ℕ :=
  max (max (max (max (Lpref p) (Qcnt p)) (Lcard p)) (((T3set p).card + 1) / 2))
    (((T4set p).card + 2) / 3)

/-- `cheap2[i]`: the cheapest feasible warehouses of customer `i` (3 for global larges, else 2). -/
noncomputable def topArcs (p : Params) (i : Fin p.nI) : List (Fin p.nJ) :=
  ((List.insertionSort
      (fun a b : ℝ × Fin p.nJ => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))
      (((List.finRange p.nJ).filter (fun j => decide (p.d i ≤ p.u j))).map
        (fun j => (p.c i j, j)))).map Prod.snd).take
    (if 0 < umax p ∧ umax p < 2 * p.d i then 3 else 2)

/-- `want[j]`: customers having `j` among their cheapest arcs, sorted by decreasing demand (stable). -/
noncomputable def wantL (p : Params) (j : Fin p.nJ) : List (Fin p.nI) :=
  List.insertionSort (fun a b : Fin p.nI => p.d b ≤ p.d a)
    ((List.finRange p.nI).filter (fun i => decide (0 < p.d i ∧ j ∈ topArcs p i)))

/-- `want_large[j]`: those in `want[j]` with `2 d > u j`. -/
noncomputable def wantLarge (p : Params) (j : Fin p.nJ) : List (Fin p.nI) :=
  (wantL p j).filter (fun k => decide (p.u j < 2 * p.d k))

/-- The set `C` of the clique for `(i, j)`. -/
noncomputable def cliqueSet (p : Params) (i : Fin p.nI) (j : Fin p.nJ) : Finset (Fin p.nI) :=
  insert i (((wantLarge p j).filter
    (fun k => decide (k ≠ i ∧ p.u j < p.d k + p.d i))).toFinset)

/-- `Lset` of warehouse `j`: customers in `lst` with `2 d > u j`. -/
noncomputable def largeSet (p : Params) (j : Fin p.nJ) : Finset (Fin p.nI) :=
  (lstFin p j).filter (fun i => p.u j < 2 * p.d i)

/-- `j` is a key of `large_sets`. -/
def largeDef (p : Params) (j : Fin p.nJ) : Prop :=
  0 < p.u j ∧ Kmax p j ≠ 1 ∧ 2 ≤ (largeSet p j).card

/-- `card_added.get(j) == 1`. -/
def card1 (p : Params) (j : Fin p.nJ) : Prop := 0 < p.u j ∧ Kmax p j = 1

/-- The partner `pk` in the cheapest-arc loop (`none` if absent or compatible with `i`). -/
noncomputable def pkOpt (p : Params) (i : Fin p.nI) (j : Fin p.nJ) : Option (Fin p.nI) :=
  match (wantL p j).find? (fun k => decide (k ≠ i)) with
  | none => none
  | some k => if p.d k + p.d i ≤ p.u j then none else some k

/-- Constraints added for the arc `(i, j)` with `j` among the cheapest arcs of `i`. -/
noncomputable def arcCon (p : Params) (v : Vars p) (i : Fin p.nI) (j : Fin p.nJ) : Prop :=
  ¬ card1 p j →
    (2 ≤ (cliqueSet p i j).card →
      ¬ (largeDef p j ∧ ∀ w ∈ cliqueSet p i j, w ∈ largeSet p j) →
        ∑ w ∈ cliqueSet p i j, (v.x w j : ℝ) ≤ (v.y j : ℝ)) ∧
    ((cliqueSet p i j).card < 2 →
      ¬ (largeDef p j ∧ i ∈ largeSet p j) →
        match pkOpt p i j with
        | none => (v.x i j : ℝ) ≤ (v.y j : ℝ)
        | some k => (v.x i j : ℝ) + (v.x k j : ℝ) ≤ (v.y j : ℝ))

/-- The cut: arc fixing, per-warehouse cardinality/large/medium rows, knapsack and open-count rows, and cheapest-arc cliques. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ (i : Fin p.nI) (j : Fin p.nJ), p.u j < p.d i → v.x i j ≤ 0) ∧
  (∀ j : Fin p.nJ, 0 < p.u j →
    (Kmax p j = 1 →
      ∑ i ∈ lstFin p j, (v.x i j : ℝ) ≤ (v.y j : ℝ)) ∧
    (Kmax p j ≠ 1 →
      (2 ≤ (largeSet p j).card →
        ∑ i ∈ largeSet p j, (v.x i j : ℝ) ≤ (v.y j : ℝ)) ∧
      (2 < Kmax p j →
        3 ≤ ((lstFin p j).filter (fun i => p.u j < 3 * p.d i)).card →
          ∑ i ∈ (lstFin p j).filter (fun i => p.u j < 3 * p.d i), (v.x i j : ℝ)
            ≤ 2 * (v.y j : ℝ)) ∧
      (1 ≤ Kmax p j → Kmax p j < (lstFin p j).card →
        ∑ i ∈ lstFin p j, (v.x i j : ℝ) ≤ (Kmax p j : ℝ) * (v.y j : ℝ)))) ∧
  (0 < Dtot p →
    Dtot p ≤ ∑ j : Fin p.nJ, p.u j * (v.y j : ℝ) ∧
    (0 < Lf p → Dtot p ≤ totalCap p →
      (Lf p : ℝ) ≤ ∑ j : Fin p.nJ, (v.y j : ℝ))) ∧
  (∀ i ∈ posSet p, ∀ j ∈ topArcs p i, arcCon p v i j)

private lemma x_nn (p : Params) (v : Vars p) (h : Feasible p v) (i j) : (0:ℝ) ≤ (v.x i j : ℝ) := by
  rcases h.hx_bin i j with h0 | h0 <;> simp [h0]

private lemma x_le_y (p : Params) (v : Vars p) (h : Feasible p v) (i j) : v.x i j ≤ v.y j := by
  rcases h.hx_bin i j with h0 | h0 <;> rcases h.hy_bin j with h1 | h1
  · omega
  · omega
  · exfalso
    have h2 := h.hcap j
    have h3 : p.d i * (v.x i j : ℝ) ≤ ∑ k : Fin p.nI, p.d k * (v.x k j : ℝ) :=
      Finset.single_le_sum (f := fun k => p.d k * (v.x k j : ℝ))
        (fun k _ => mul_nonneg (p.hd_pos k).le (x_nn p v h k j)) (Finset.mem_univ i)
    rw [h0] at h3
    rw [h1] at h2
    have := p.hd_pos i
    simp at h2 h3
    linarith
  · omega

private lemma fix_x (p : Params) (v : Vars p) (h : Feasible p v) (i j) (hd : p.u j < p.d i) :
    v.x i j ≤ 0 := by
  by_contra hc
  have h0 : v.x i j = 1 := by rcases h.hx_bin i j with h0 | h0 <;> omega
  have h2 := h.hcap j
  have h3 : p.d i * (v.x i j : ℝ) ≤ ∑ k : Fin p.nI, p.d k * (v.x k j : ℝ) :=
    Finset.single_le_sum (f := fun k => p.d k * (v.x k j : ℝ))
      (fun k _ => mul_nonneg (p.hd_pos k).le (x_nn p v h k j)) (Finset.mem_univ i)
  rw [h0] at h3
  have hu := p.hu_nn j
  have hy : (v.y j : ℝ) ≤ 1 := by
    rcases h.hy_bin j with h1 | h1 <;> simp [h1]
  simp at h3
  nlinarith

private lemma exch {α : Type*} (a : α) (rest M : List α) (hM : M.Subperm (a :: rest)) (hne : M ≠ []) :
    ∃ m M'', M.Perm (m :: M'') ∧ M''.Subperm rest ∧ (m = a ∨ m ∈ rest) := by
  obtain ⟨l, hl, hs⟩ := hM
  rw [List.sublist_cons_iff] at hs
  rcases hs with hs | ⟨r, rfl, hr⟩
  · cases l with
    | nil => exact absurd (List.perm_nil.mp hl.symm) hne
    | cons m M'' =>
      refine ⟨m, M'', hl.symm, ?_, Or.inr (hs.subset (List.mem_cons_self))⟩
      exact ((List.sublist_cons_self m M'').trans hs).subperm
  · exact ⟨a, r, hl.symm, hr.subperm, Or.inl rfl⟩

private lemma count_bound (p : Params) (v : Vars p) (h : Feasible p v) (T : Finset (Fin p.nI))
    (j : Fin p.nJ) (n : ℕ)
    (hn : ∀ S : Finset (Fin p.nI), S ⊆ T → ∑ i ∈ S, p.d i ≤ p.u j → S.card ≤ n) :
    ∑ i ∈ T, (v.x i j : ℝ) ≤ (n : ℝ) * (v.y j : ℝ) := by
  rcases h.hy_bin j with h1 | h1
  · rw [h1]
    simp only [Int.cast_zero, mul_zero]
    apply Finset.sum_nonpos
    intro i _
    have := x_le_y p v h i j
    have : v.x i j ≤ 0 := by omega
    exact_mod_cast this
  · rw [h1]
    set S := T.filter (fun i => v.x i j = 1) with hS
    have hsum : ∑ i ∈ T, (v.x i j : ℝ) = S.card := by
      rw [hS, Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      rcases h.hx_bin i j with h0 | h0 <;> simp [h0]
    have hd : ∑ i ∈ S, p.d i ≤ p.u j := by
      have e : ∑ i ∈ S, p.d i = ∑ i ∈ T, p.d i * (v.x i j : ℝ) := by
        rw [hS, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        rcases h.hx_bin i j with h0 | h0 <;> simp [h0]
      rw [e]
      have h2 := h.hcap j
      rw [h1] at h2
      refine le_trans ?_ (by simpa using h2)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        (fun k _ _ => mul_nonneg (p.hd_pos k).le (x_nn p v h k j))
    have := hn S (Finset.filter_subset _ _) hd
    rw [hsum]
    simp only [Int.cast_one, mul_one]
    exact_mod_cast this

private lemma few_bound (p : Params) (u : ℝ) (hu : 0 ≤ u) (k : ℕ) (hk : 0 < k)
    (S : Finset (Fin p.nI)) (hS : ∀ i ∈ S, u < (k : ℝ) * p.d i)
    (hsum : ∑ i ∈ S, p.d i ≤ u) : S.card < k := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hk
  · have h1 : ∑ i ∈ S, u < ∑ i ∈ S, (k : ℝ) * p.d i := Finset.sum_lt_sum_of_nonempty hne hS
    rw [Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul] at h1
    by_contra hc
    push_neg at hc
    have hc' : (k : ℝ) ≤ S.card := by exact_mod_cast hc
    nlinarith [mul_le_mul_of_nonneg_right hc' hu, mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) k)]

private lemma pair_bound (p : Params) (j : Fin p.nJ) (T : Finset (Fin p.nI))
    (hT : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → p.u j < p.d a + p.d b)
    (S : Finset (Fin p.nI)) (hS : S ⊆ T) (hsum : ∑ i ∈ S, p.d i ≤ p.u j) : S.card ≤ 1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
  have h1 : ∑ i ∈ ({a, b} : Finset (Fin p.nI)), p.d i ≤ ∑ i ∈ S, p.d i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
      (fun k _ _ => (p.hd_pos k).le)
  rw [Finset.sum_pair hab] at h1
  have := hT a (hS ha) b (hS hb) hab
  linarith

private lemma pref_ge (cap : ℝ) : ∀ (L : List ℝ) (s : ℝ) (M : List ℝ), L.Pairwise (· ≤ ·) →
    (∀ x ∈ L, 0 ≤ x) → M.Subperm L → s + M.sum ≤ cap → M.length ≤ greedyCount cap s L := by
  intro L
  induction L with
  | nil =>
    intro s M _ _ hM _
    have := List.subperm_nil.mp hM
    simp [this]
  | cons a rest ih =>
    intro s M hp hnn hM hsum
    by_cases hne : M = []
    · simp [hne]
    obtain ⟨m, M'', hperm, hsub, hm⟩ := exch a rest M hM hne
    rw [List.pairwise_cons] at hp
    have ham : a ≤ m := by
      rcases hm with rfl | hm
      · exact le_rfl
      · exact hp.1 m hm
    have hnnr : ∀ x ∈ rest, 0 ≤ x := fun x hx => hnn x (List.mem_cons_of_mem _ hx)
    have hM''nn : 0 ≤ M''.sum :=
      List.sum_nonneg (fun x hx => hnnr x (hsub.subset hx))
    rw [hperm.sum_eq, List.sum_cons] at hsum
    rw [hperm.length_eq, List.length_cons]
    by_cases hc : s + a ≤ cap
    · simp only [greedyCount, if_pos hc]
      have := ih (s + a) M'' hp.2 hnnr hsub (by linarith)
      omega
    · exfalso; linarith

private lemma kmax_bound (p : Params) (j : Fin p.nJ) (S : Finset (Fin p.nI))
    (hS : S ⊆ lstFin p j) (hsum : ∑ i ∈ S, p.d i ≤ p.u j) : S.card ≤ Kmax p j := by
  set B := (List.finRange p.nI).filter (fun i => decide (0 < p.d i ∧ p.d i ≤ p.u j)) with hB
  have hsub : S.toList.Subperm B := List.subperm_of_subset S.nodup_toList (by
    intro i hi
    have hi' := hS (Finset.mem_toList.mp hi)
    simp only [lstFin, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    simp [hB, hi'])
  obtain ⟨l, hl, hs⟩ := hsub
  have h1 : (S.toList.map p.d).Subperm (B.map p.d) := ⟨l.map p.d, hl.map p.d, hs.map p.d⟩
  have e : lstAsc p j = List.insertionSort (fun a b : ℝ => a ≤ b) (B.map p.d) := rfl
  have h2 := pref_ge (p.u j) (lstAsc p j) 0 (S.toList.map p.d)
    (by rw [e]; exact List.pairwise_insertionSort _ _)
    (by
      rw [e]
      intro x hx
      have := (List.perm_insertionSort (fun a b : ℝ => a ≤ b) (B.map p.d)).subset hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp this
      exact (p.hd_pos i).le)
    (by rw [e]; exact h1.trans (List.perm_insertionSort _ _).symm.subperm)
    (by rw [Finset.sum_map_toList]; linarith)
  simpa [Kmax] using h2

private def openSet (p : Params) (v : Vars p) : Finset (Fin p.nJ) :=
  Finset.univ.filter (fun j => v.y j = 1)

private lemma mem_openSet (p : Params) (v : Vars p) (j : Fin p.nJ) :
    j ∈ openSet p v ↔ v.y j = 1 := by
  simp [openSet]

private lemma sum_y_eq (p : Params) (v : Vars p) (h : Feasible p v) :
    ∑ j, (v.y j : ℝ) = ((openSet p v).card : ℝ) := by
  rw [openSet, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rcases h.hy_bin j with h1 | h1 <;> simp [h1]

private lemma sum_uy_eq (p : Params) (v : Vars p) (h : Feasible p v) :
    ∑ j, p.u j * (v.y j : ℝ) = ∑ j ∈ openSet p v, p.u j := by
  rw [openSet, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rcases h.hy_bin j with h1 | h1 <;> simp [h1]

private lemma dtot_le (p : Params) (v : Vars p) (h : Feasible p v) :
    Dtot p ≤ ∑ j, p.u j * (v.y j : ℝ) := by
  have e1 : ∑ j, ∑ i, p.d i * (v.x i j : ℝ) = ∑ i, p.d i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    have := h.hassign i
    have h' : ∑ j, (v.x i j : ℝ) = 1 := by exact_mod_cast this
    rw [h']; ring
  unfold Dtot
  rw [← e1]
  exact Finset.sum_le_sum (fun j _ => h.hcap j)

private lemma exists_one (p : Params) (v : Vars p) (h : Feasible p v) (i : Fin p.nI) :
    ∃ j, v.x i j = 1 := by
  by_contra hc
  push_neg at hc
  have h0 : ∑ j, v.x i j = 0 := Finset.sum_eq_zero (fun j _ => by
    rcases h.hx_bin i j with h0 | h0
    · exact h0
    · exact absurd h0 (hc j))
  have := h.hassign i
  omega

private lemma sum_d_le (p : Params) (v : Vars p) (h : Feasible p v) (j : Fin p.nJ)
    (hj : v.y j = 1) (S : Finset (Fin p.nI)) (hS : ∀ i ∈ S, v.x i j = 1) :
    ∑ i ∈ S, p.d i ≤ p.u j := by
  have h2 := h.hcap j
  rw [hj] at h2
  calc ∑ i ∈ S, p.d i = ∑ i ∈ S, p.d i * (v.x i j : ℝ) :=
        Finset.sum_congr rfl (fun i hi => by rw [hS i hi]; simp)
    _ ≤ ∑ i, p.d i * (v.x i j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun k _ _ => mul_nonneg (p.hd_pos k).le (x_nn p v h k j))
    _ ≤ p.u j := by simpa using h2

private lemma cover_sum (p : Params) (v : Vars p) (h : Feasible p v) (T : Finset (Fin p.nI)) :
    T.card ≤ ∑ j ∈ openSet p v, (T.filter (fun i => v.x i j = 1)).card := by
  have hsub : T ⊆ (openSet p v).biUnion (fun j => T.filter (fun i => v.x i j = 1)) := by
    intro i hi
    obtain ⟨j, hj⟩ := exists_one p v h i
    rw [Finset.mem_biUnion]
    refine ⟨j, ?_, Finset.mem_filter.mpr ⟨hi, hj⟩⟩
    rw [mem_openSet]
    have := x_le_y p v h i j
    rcases h.hy_bin j with h1 | h1 <;> omega
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

private lemma cover_bound (p : Params) (v : Vars p) (h : Feasible p v) (T : Finset (Fin p.nI))
    (m : ℕ)
    (hm : ∀ j, v.y j = 1 → ∀ S ⊆ T, (∀ i ∈ S, v.x i j = 1) → S.card ≤ m) :
    T.card ≤ m * (openSet p v).card := by
  calc T.card ≤ _ := cover_sum p v h T
    _ ≤ ∑ j ∈ openSet p v, m := Finset.sum_le_sum (fun j hj =>
        hm j ((mem_openSet p v j).mp hj) _ (Finset.filter_subset _ _)
          (fun i hi => (Finset.mem_filter.mp hi).2))
    _ = m * (openSet p v).card := by simp [mul_comm]

private lemma le_umax (p : Params) (j : Fin p.nJ) : p.u j ≤ umax p := by
  have hperm : (usSorted p).Perm (List.ofFn p.u) := List.perm_insertionSort _ _
  have hsorted : (usSorted p).Pairwise (· ≥ ·) := List.pairwise_insertionSort _ _
  have hmem : p.u j ∈ usSorted p := hperm.mem_iff.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
  unfold umax
  generalize usSorted p = L at *
  cases L with
  | nil => simp at hmem
  | cons a t =>
    rw [List.pairwise_cons] at hsorted
    rcases List.mem_cons.mp hmem with h | h
    · simp [h]
    · exact hsorted.1 _ h

private lemma pref_loop_le (D : ℝ) : ∀ (L : List ℝ) (s : ℝ) (n : ℕ) (M : List ℝ),
    L.Pairwise (· ≥ ·) → M.Subperm L → D ≤ s + M.sum →
    (prefLoop D s n L).2 ≤ n + M.length := by
  intro L
  induction L with
  | nil => intro s n M _ _ _; simp [prefLoop]
  | cons a rest ih =>
    intro s n M hp hM hsum
    by_cases hc : s ≥ D
    · simp [prefLoop, hc]
    have hne : M ≠ [] := by
      rintro rfl
      simp at hsum
      linarith
    obtain ⟨m, M'', hperm, hsub, hm⟩ := exch a rest M hM hne
    rw [List.pairwise_cons] at hp
    have ham : m ≤ a := by
      rcases hm with rfl | hm
      · exact le_rfl
      · exact hp.1 m hm
    rw [hperm.sum_eq, List.sum_cons] at hsum
    rw [hperm.length_eq, List.length_cons]
    simp only [prefLoop, if_neg hc]
    have := ih (s + a) (n + 1) M'' hp.2 hsub (by linarith)
    omega

private lemma nat_loop_le (target : ℕ) : ∀ (L : List ℕ) (a n : ℕ) (M : List ℕ),
    L.Pairwise (· ≥ ·) → M.Subperm L → target ≤ a + M.sum →
    (natLoop target a n L).2 ≤ n + M.length := by
  intro L
  induction L with
  | nil => intro a n M _ _ _; simp [natLoop]
  | cons b rest ih =>
    intro a n M hp hM hsum
    by_cases hc : a ≥ target
    · simp [natLoop, hc]
    have hne : M ≠ [] := by
      rintro rfl
      simp at hsum
      omega
    obtain ⟨m, M'', hperm, hsub, hm⟩ := exch b rest M hM hne
    rw [List.pairwise_cons] at hp
    have ham : m ≤ b := by
      rcases hm with rfl | hm
      · exact le_rfl
      · exact hp.1 m hm
    rw [hperm.sum_eq, List.sum_cons] at hsum
    rw [hperm.length_eq, List.length_cons]
    simp only [natLoop, if_neg hc]
    have := ih (a + b) (n + 1) M'' hp.2 hsub (by omega)
    omega

private lemma lpref_le (p : Params) (v : Vars p) (h : Feasible p v) :
    Lpref p ≤ (openSet p v).card := by
  have hsub : ((openSet p v).toList.map p.u).Subperm (usSorted p) := by
    obtain ⟨l, hl, hs⟩ : (openSet p v).toList.Subperm (List.finRange p.nJ) :=
      List.subperm_of_subset (openSet p v).nodup_toList (fun j _ => List.mem_finRange j)
    have h3 : ((openSet p v).toList.map p.u).Subperm (List.ofFn p.u) := by
      rw [List.ofFn_eq_map]
      exact ⟨l.map p.u, hl.map p.u, hs.map p.u⟩
    exact h3.trans (List.perm_insertionSort _ _).symm.subperm
  have := pref_loop_le (Dtot p) (usSorted p) 0 0 _ (List.pairwise_insertionSort _ _) hsub
    (by
      rw [Finset.sum_map_toList]
      have := dtot_le p v h
      rw [sum_uy_eq p v h] at this
      linarith)
  simpa [Lpref] using this

private lemma posSet_eq (p : Params) : posSet p = Finset.univ := by
  ext i
  simp [posSet, p.hd_pos i]

private lemma lcard_le (p : Params) (v : Vars p) (h : Feasible p v) :
    Lcard p ≤ (openSet p v).card := by
  unfold Lcard
  split_ifs with hlt
  · exact Nat.zero_le _
  · set O' := (openSet p v).filter (fun j => 0 < p.u j) with hO'
    have hsub : (O'.toList.map (Kmax p)).Subperm (Kvals p) := by
      obtain ⟨l, hl, hs⟩ : O'.toList.Subperm
          ((List.finRange p.nJ).filter (fun j => decide (0 < p.u j))) :=
        List.subperm_of_subset O'.nodup_toList (by
          intro j hj
          have := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
          simp [this])
      have h4 : (O'.toList.map (Kmax p)).Subperm
          (((List.finRange p.nJ).filter (fun j => decide (0 < p.u j))).map (Kmax p)) :=
        ⟨l.map (Kmax p), hl.map (Kmax p), hs.map (Kmax p)⟩
      exact h4.trans (List.perm_insertionSort _ _).symm.subperm
    have hcov : (posSet p).card ≤ ∑ j ∈ O', Kmax p j := by
      rw [posSet_eq]
      refine (cover_sum p v h Finset.univ).trans ?_
      have hne : ∀ j ∈ openSet p v,
          (Finset.univ.filter (fun i => v.x i j = 1)).card ≠ 0 → 0 < p.u j := by
        intro j _ hc
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
        have hx := (Finset.mem_filter.mp hi).2
        by_contra hu
        have := fix_x p v h i j (by have := p.hd_pos i; have := p.hu_nn j; linarith)
        omega
      rw [← Finset.sum_filter_of_ne hne]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hj' := Finset.mem_filter.mp hj
      apply kmax_bound p j
      · intro i hi
        have hx := (Finset.mem_filter.mp hi).2
        simp only [lstFin, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨p.hd_pos i, ?_⟩
        by_contra hgt
        have := fix_x p v h i j (by linarith)
        omega
      · exact sum_d_le p v h j ((mem_openSet p v j).mp hj'.1) _
          (fun i hi => (Finset.mem_filter.mp hi).2)
    have := nat_loop_le (posSet p).card (Kvals p) 0 0 (O'.toList.map (Kmax p))
      (List.pairwise_insertionSort _ _) hsub
      (by rw [Finset.sum_map_toList]; simpa using hcov)
    have hl : O'.card ≤ (openSet p v).card := Finset.card_filter_le _ _
    simp only [List.length_map, Finset.length_toList] at this
    omega

private lemma cnt_le (p : Params) (v : Vars p) (h : Feasible p v) (T : Finset (Fin p.nI))
    (k : ℕ) (hk : 0 < k) (hT' : ∀ i ∈ T, umax p < (k : ℝ) * p.d i) :
    T.card ≤ (k - 1) * (openSet p v).card := by
  apply cover_bound p v h T
  intro j hj S hS hx
  have := few_bound p (p.u j) (p.hu_nn j) k hk S
    (fun i hi => lt_of_le_of_lt (le_umax p j) (hT' i (hS hi)))
    (sum_d_le p v h j hj S hx)
  omega

private lemma lf_le (p : Params) (v : Vars p) (h : Feasible p v) :
    Lf p ≤ (openSet p v).card := by
  have hQ : (Qcnt p) ≤ (openSet p v).card := by
    have := cnt_le p v h ((posSet p).filter (fun i => p.d i ≤ umax p ∧ umax p < 2 * p.d i)) 2
      (by norm_num) (by
        intro i hi
        have := (Finset.mem_filter.mp hi).2.2
        push_cast; exact this)
    simpa [Qcnt] using this
  have hT3 : ((T3set p).card + 1) / 2 ≤ (openSet p v).card := by
    have := cnt_le p v h (T3set p) 3 (by norm_num) (by
      intro i hi
      have := (Finset.mem_filter.mp hi).2.2.2
      push_cast; exact this)
    simp only [Nat.add_one_sub_one] at this
    omega
  have hT4 : ((T4set p).card + 2) / 3 ≤ (openSet p v).card := by
    have := cnt_le p v h (T4set p) 4 (by norm_num) (by
      intro i hi
      have := (Finset.mem_filter.mp hi).2.2.2
      push_cast; exact this)
    have h4 : 4 - 1 = 3 := rfl
    rw [h4] at this
    omega
  unfold Lf
  have := lpref_le p v h
  have := lcard_le p v h
  omega

private lemma mem_clique (p : Params) (i a : Fin p.nI) (j : Fin p.nJ)
    (ha : a ∈ cliqueSet p i j) :
    a = i ∨ (a ≠ i ∧ p.u j < p.d a + p.d i ∧ p.u j < 2 * p.d a) := by
  unfold cliqueSet wantLarge at ha
  rw [Finset.mem_insert] at ha
  rcases ha with ha | ha
  · exact Or.inl ha
  · right
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ha
    exact ⟨ha.2.1, ha.2.2, ha.1.2⟩

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hv
  have h : Feasible p v := hv
  refine ⟨fun i j hd => fix_x p v h i j hd, ?_, ?_, ?_⟩
  · intro j hj
    have hK : ∀ T : Finset (Fin p.nI), ∀ n : ℕ,
        (∀ S : Finset (Fin p.nI), S ⊆ T → ∑ i ∈ S, p.d i ≤ p.u j → S.card ≤ n) →
        ∑ i ∈ T, (v.x i j : ℝ) ≤ (n : ℝ) * (v.y j : ℝ) := fun T n hn =>
      count_bound p v h T j n hn
    refine ⟨fun hK1 => ?_, fun hK1 => ⟨fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩⟩
    · have := hK (lstFin p j) 1 (fun S hS hs => by
        have := kmax_bound p j S hS hs
        omega)
      simpa using this
    · have := hK (largeSet p j) 1 (fun S hS hs => by
        have := few_bound p (p.u j) (p.hu_nn j) 2 (by norm_num) S (fun i hi => by
          have := hS hi
          simp only [largeSet, Finset.mem_filter] at this
          push_cast; linarith [this.2]) hs
        omega)
      simpa using this
    · have := hK ((lstFin p j).filter (fun i => p.u j < 3 * p.d i)) 2 (fun S hS hs => by
        have := few_bound p (p.u j) (p.hu_nn j) 3 (by norm_num) S (fun i hi => by
          have := hS hi
          simp only [Finset.mem_filter] at this
          push_cast; linarith [this.2]) hs
        omega)
      simpa using this
    · exact hK (lstFin p j) (Kmax p j) (fun S hS hs => kmax_bound p j S hS hs)
  · intro hD
    refine ⟨dtot_le p v h, fun _ _ => ?_⟩
    rw [sum_y_eq p v h]
    exact_mod_cast lf_le p v h
  · intro i _ j _
    unfold arcCon
    intro _
    constructor
    · intro _ _
      have := count_bound p v h (cliqueSet p i j) j 1 (fun S hS hs =>
        pair_bound p j (cliqueSet p i j) (by
          intro a ha b hb hab
          rcases mem_clique p i a j ha with h1 | h1 <;> rcases mem_clique p i b j hb with h2 | h2
          · exact absurd (h1.trans h2.symm) hab
          · linarith [h1 ▸ h2.2.1]
          · linarith [h2 ▸ h1.2.1]
          · linarith [h1.2.2, h2.2.2]) S hS hs)
      simpa using this
    · intro _ _
      split
      · have := x_le_y p v h i j
        exact_mod_cast this
      · rename_i k hk
        unfold pkOpt at hk
        rcases hf : (wantL p j).find? (fun k => decide (k ≠ i)) with _ | k0
        · rw [hf] at hk
          simp at hk
        · have hk0 : k0 ≠ i := by
            have := List.find?_some hf
            simpa using this
          rw [hf] at hk
          simp only at hk
          by_cases hc : p.d k0 + p.d i ≤ p.u j
          · simp [hc] at hk
          · simp only [hc, if_false, Option.some.injEq] at hk
            subst hk
            have := count_bound p v h {i, k0} j 1 (fun S hS hs =>
              pair_bound p j {i, k0} (by
                intro a ha b hb hab
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
                push_neg at hc
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                · exact absurd rfl hab
                · linarith
                · linarith
                · exact absurd rfl hab) S hS hs)
            rw [Finset.sum_pair hk0.symm] at this
            simpa using this

end EvoCut.Cwlp.CutProof
