/- LIBRARY LABELS
name:       cwlp_sonnet_loriol_20261123_020929_sonnet_agent
claim:      valid
problem:    cwlp
python:     cwlp_sonnet_loriol_20261123_020929_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Combine Parent 2's best-performing structure (links x[i,j] <= y[j] on the 2 cheapest warehouses, min-open cardinality row, global count rows) with Parent 1's idea of a demand-aware lifted row. Instead of a count row alone, I add a strengthened global count row per warehouse and a single block row for the largest customers per warehouse. All rows are valid: if y[j]=0 every x[i,j]=0. If y[j]=1, any ...
families:   fixing x = 0; strong linking; minimum number of warehouses; customers per warehouse
labels:     variable fixing x_ij = 0 when demand exceeds capacity; strong linking x_ij <= y_j on the two cheapest warehouses; minimum number of open facilities (cover of total demand by largest capacities); capacity-based customer count bound sum_i x_ij <= n_j y_j; block-restricted count bound over the 60 largest-demand customers; facility cover by capacity
techniques: a customer with demand above warehouse capacity cannot be assigned to it, since its demand term is bounded by the capacity row; x_ij = 1 forces y_j = 1 because the capacity row with y_j = 0 forces zero load; each customer is assigned to exactly one warehouse, so total demand is at most the capacity of the open warehouses; the open warehouse capacities form a sub-multiset of the capacities sorted in decreasing order, so the greedy loop count is at most the number of open warehouses; exchange lemma for sub-permutations: peel off the head element of the sorted list and recurse; the number of customers assigned to j is the cardinality of a set whose demand sum is within u_j, so it is bounded by the greedy prefix count of sorted ascending demands; case split on y_j: if y_j = 0 every x_ij is 0, if y_j = 1 apply the cardinality bound; the same prefix-count bound restricted to a customer subset (the top-60 demand block) by taking the sub-list of its demands
summary:    The cut combines fixings x_ij = 0 for demand above capacity, strong linking x_ij <= y_j on each customer's two cheapest warehouses, a lower bound on the number of open warehouses from covering total demand, and cardinality rows sum_i x_ij <= n_j y_j over all customers and over a 60-customer high-demand block. The proof derives x_ij <= y_j and the fixings from the capacity constraint and nonnegative demands, bounds the open count by a greedy sorted-capacity argument via a sub-permutation exchange lemma, and bounds the assigned count by a greedy ascending-demand prefix argument applied to the se
lines:      267 (proof part 214)
prover:     sonnet agent   source: cwlp_sonnet_loriol_20261123_020929_sonnet_agent   added: 2026-11-30
lemmas:
  lemma x_nn (p : Params) (v : Vars p) (h : Feasible p v) (i j) : (0:ℝ) ≤ (v.x i j : ℝ)
  lemma x_le_y (p : Params) (v : Vars p) (h : Feasible p v) (i j) : v.x i j ≤ v.y j
  lemma fix_x (p : Params) (v : Vars p) (h : Feasible p v) (i j) (hd : p.d i > p.u j)
  lemma exch (a : ℝ) (rest M : List ℝ) (hM : M.Subperm (a :: rest)) (hne : M ≠ [])
  lemma pref_le (cap : ℝ) : ∀ (L : List ℝ) (s : ℝ) (M : List ℝ), L.Pairwise (· ≤ ·) →
  lemma loop_le (D : ℝ) : ∀ (L : List ℝ) (acc : ℝ) (M : List ℝ), L.Pairwise (· ≥ ·) →
  lemma card_le_pref (L0 : List ℝ) (hL0 : ∀ x ∈ L0, 0 ≤ x) (M : List ℝ)
  lemma count_bound (p : Params) (v : Vars p) (h : Feasible p v) (T : Finset (Fin p.nI))
  lemma set_bound (p : Params) (B : List (Fin p.nI)) (S : Finset (Fin p.nI))
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Cwlp

open BigOperators Finset

namespace EvoCut.Cwlp.CutProof

open Classical

/-- The 2 cheapest warehouses for customer `i`, in the stable order of Python's `sorted(J, key=c[i,·])[:2]`. -/
noncomputable def cheapest2 (p : Params) (i : Fin p.nI) : Finset (Fin p.nJ) :=
  Finset.univ.filter fun j =>
    (Finset.univ.filter fun jj : Fin p.nJ =>
      p.c i jj < p.c i j ∨ (p.c i jj = p.c i j ∧ jj < j)).card < 2

/-- The loop computing `k` in the code: number of capacities added until the accumulated capacity reaches `D`. -/
noncomputable def loopK (D : ℝ) : List ℝ → ℝ → ℕ
  | [], _ => 0
  | cap :: rest, acc => if acc ≥ D then 0 else loopK D rest (acc + cap) + 1

/-- The value `k` of the code: warehouses taken in decreasing capacity order until the total demand is covered. -/
noncomputable def kOpen (p : Params) : ℕ :=
  loopK (∑ i, p.d i) ((List.ofFn p.u).insertionSort (· ≥ ·)) 0

/-- The greedy prefix count `n`: how many of the sorted demands fit within `cap`, starting from sum `s`. -/
noncomputable def prefCount (cap : ℝ) : List ℝ → ℝ → ℕ
  | [], _ => 0
  | dv :: rest, s => if s + dv > cap then 0 else prefCount cap rest (s + dv) + 1

/-- The count `n` for warehouse `j` over all customers (demands sorted increasingly). -/
noncomputable def nCount (p : Params) (j : Fin p.nJ) : ℕ :=
  prefCount (p.u j) ((List.ofFn p.d).insertionSort (· ≤ ·)) 0

/-- The block of the (at most) 60 customers with largest demand, with stable tie-breaking by index. -/
noncomputable def blk (p : Params) : Finset (Fin p.nI) :=
  Finset.univ.filter fun i =>
    (Finset.univ.filter fun i' : Fin p.nI =>
      p.d i' > p.d i ∨ (p.d i' = p.d i ∧ i' < i)).card < 60

/-- The count `n` for warehouse `j` over the block customers (demands sorted increasingly). -/
noncomputable def blkCount (p : Params) (j : Fin p.nJ) : ℕ :=
  prefCount (p.u j) (((blk p).toList.map p.d).insertionSort (· ≤ ·)) 0

/-- The cut: fixings `x = 0` when `d i > u j`, links on 2 cheapest warehouses, min-open row, count rows, block rows. -/
noncomputable def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ (i : Fin p.nI) (j : Fin p.nJ), p.d i > p.u j → v.x i j ≤ 0) ∧
  (∀ i : Fin p.nI, ∀ j ∈ cheapest2 p i, v.x i j ≤ v.y j) ∧
  (1 < kOpen p → ((kOpen p : ℕ) : ℤ) ≤ ∑ j : Fin p.nJ, v.y j) ∧
  (∀ j : Fin p.nJ, nCount p j < p.nI →
      ∑ i : Fin p.nI, v.x i j ≤ ((nCount p j : ℕ) : ℤ) * v.y j) ∧
  (2 ≤ (blk p).card → ∀ j : Fin p.nJ, blkCount p j < (blk p).card →
      ∑ i ∈ blk p, v.x i j ≤ ((blkCount p j : ℕ) : ℤ) * v.y j)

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

private lemma fix_x (p : Params) (v : Vars p) (h : Feasible p v) (i j) (hd : p.d i > p.u j) :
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

private lemma exch (a : ℝ) (rest M : List ℝ) (hM : M.Subperm (a :: rest)) (hne : M ≠ []) :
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

private lemma pref_le (cap : ℝ) : ∀ (L : List ℝ) (s : ℝ) (M : List ℝ), L.Pairwise (· ≤ ·) →
    (∀ x ∈ L, 0 ≤ x) → M.Subperm L → s + M.sum ≤ cap → M.length ≤ prefCount cap L s := by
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
    by_cases hc : s + a > cap
    · exfalso; linarith
    · simp only [prefCount, if_neg hc]
      have := ih (s + a) M'' hp.2 hnnr hsub (by linarith)
      omega

private lemma loop_le (D : ℝ) : ∀ (L : List ℝ) (acc : ℝ) (M : List ℝ), L.Pairwise (· ≥ ·) →
    M.Subperm L → D ≤ acc + M.sum → loopK D L acc ≤ M.length := by
  intro L
  induction L with
  | nil => intro acc M _ _ _; simp [loopK]
  | cons a rest ih =>
    intro acc M hp hM hsum
    by_cases hc : acc ≥ D
    · simp [loopK, hc]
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
    simp only [loopK, if_neg hc]
    have := ih (acc + a) M'' hp.2 hsub (by linarith)
    omega

private lemma card_le_pref (L0 : List ℝ) (hL0 : ∀ x ∈ L0, 0 ≤ x) (M : List ℝ)
    (hM : M.Subperm L0) (cap : ℝ) (h : M.sum ≤ cap) :
    M.length ≤ prefCount cap (L0.insertionSort (· ≤ ·)) 0 := by
  apply pref_le cap _ 0 M (List.pairwise_insertionSort _ _)
  · intro x hx
    exact hL0 x ((List.perm_insertionSort _ _).subset hx)
  · exact hM.trans (List.perm_insertionSort _ _).symm.subperm
  · linarith

private lemma count_bound (p : Params) (v : Vars p) (h : Feasible p v) (T : Finset (Fin p.nI))
    (j : Fin p.nJ) (n : ℕ)
    (hn : ∀ S : Finset (Fin p.nI), S ⊆ T → ∑ i ∈ S, p.d i ≤ p.u j → S.card ≤ n) :
    ∑ i ∈ T, v.x i j ≤ (n : ℤ) * v.y j := by
  rcases h.hy_bin j with h1 | h1
  · rw [h1]
    simp only [mul_zero]
    apply Finset.sum_nonpos
    intro i _
    have := x_le_y p v h i j
    omega
  · rw [h1]
    set S := T.filter (fun i => v.x i j = 1) with hS
    have hsum : ∑ i ∈ T, v.x i j = S.card := by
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
    omega

private lemma set_bound (p : Params) (B : List (Fin p.nI)) (S : Finset (Fin p.nI))
    (hS : ∀ i ∈ S, i ∈ B) (cap : ℝ) (hc : ∑ i ∈ S, p.d i ≤ cap) :
    S.card ≤ prefCount cap (((B.map p.d)).insertionSort (· ≤ ·)) 0 := by
  have hsub : S.toList.Subperm B := List.subperm_of_subset S.nodup_toList (by
    intro i hi; exact hS i (Finset.mem_toList.mp hi))
  obtain ⟨l, hl, hs⟩ := hsub
  have h1 := card_le_pref (B.map p.d) (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact (p.hd_pos i).le)
    (S.toList.map p.d) ⟨l.map p.d, hl.map p.d, hs.map p.d⟩ cap (by
      rw [Finset.sum_map_toList]; exact hc)
  simpa using h1

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hv
  have h : Feasible p v := hv
  refine ⟨fun i j hd => fix_x p v h i j hd, fun i j _ => x_le_y p v h i j, ?_, ?_, ?_⟩
  · intro _
    set O := Finset.univ.filter (fun j : Fin p.nJ => v.y j = 1) with hO
    have hy : ∑ j, v.y j = (O.card : ℤ) := by
      rw [hO, Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      rcases h.hy_bin j with h1 | h1 <;> simp [h1]
    have hD : ∑ i, p.d i ≤ ∑ j ∈ O, p.u j := by
      have e1 : ∑ j, ∑ i, p.d i * (v.x i j : ℝ) = ∑ i, p.d i := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum]
        have := h.hassign i
        have h' : ∑ j, (v.x i j : ℝ) = 1 := by exact_mod_cast this
        rw [h']; ring
      have e2 : ∑ j, p.u j * (v.y j : ℝ) = ∑ j ∈ O, p.u j := by
        rw [hO, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        rcases h.hy_bin j with h1 | h1 <;> simp [h1]
      rw [← e1, ← e2]
      exact Finset.sum_le_sum (fun j _ => h.hcap j)
    have hsub : O.toList.Subperm (List.finRange p.nJ) :=
      List.subperm_of_subset O.nodup_toList (fun j _ => List.mem_finRange j)
    obtain ⟨l, hl, hs⟩ := hsub
    have hsub2 : (O.toList.map p.u).Subperm ((List.ofFn p.u).insertionSort (· ≥ ·)) := by
      have h3 : (O.toList.map p.u).Subperm (List.ofFn p.u) := by
        rw [List.ofFn_eq_map]
        exact ⟨l.map p.u, hl.map p.u, hs.map p.u⟩
      exact h3.trans (List.perm_insertionSort _ _).symm.subperm
    have hk := loop_le (∑ i, p.d i) ((List.ofFn p.u).insertionSort (· ≥ ·)) 0 (O.toList.map p.u)
      (List.pairwise_insertionSort _ _) hsub2
      (by rw [Finset.sum_map_toList]; linarith)
    rw [hy]
    unfold kOpen
    simp only [List.length_map, Finset.length_toList] at hk
    exact_mod_cast hk
  · intro j _
    refine count_bound p v h Finset.univ j _ ?_
    intro S _ hS
    have := set_bound p (List.finRange p.nI) S (fun i _ => List.mem_finRange i) _ hS
    unfold nCount
    rw [List.ofFn_eq_map]
    exact this
  · intro _ j _
    refine count_bound p v h (blk p) j _ ?_
    intro S hS1 hS2
    exact set_bound p (blk p).toList S (fun i hi => Finset.mem_toList.mpr (hS1 hi)) _ hS2

end EvoCut.Cwlp.CutProof
