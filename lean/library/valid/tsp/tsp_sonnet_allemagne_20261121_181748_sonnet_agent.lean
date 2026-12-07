/- LIBRARY LABELS
name:       tsp_sonnet_allemagne_20261121_181748_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_sonnet_allemagne_20261121_181748_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Both parents share the same base (two-cycle rows, lifted MTZ rows, depot-linked bounds on u). Parent 1, the stronger one, adds triples on mutual 5-nearest neighbours. Parent 2 contributes a lighter, more selective family of triples and sets on the 4 nearest neighbours. I keep Parent 1's mutual-neighbour triples, its 4-set (city plus 3 nearest) and its sparse 6-set, and I take Parent 2's selective ...
families:   2-cycle elimination; lifted MTZ; depot position bounds; subtour on node sets
labels:     2-cycle elimination; lifted MTZ constraints (Desrochers-Laporte); depot-linked MTZ bounds on position variables u; subtour elimination on node sets (DFJ) for small neighbour-based sets
techniques: each city has exactly one successor: 0/1 row sum equal to 1 gives a successor function nxt; sum of binaries equal to 1 has one nonzero term, so x i j = [j = nxt i]; nxt is injective, hence bijective, so every city also has a unique predecessor prv; MTZ positions increase by exactly one along arcs not entering the depot (telescoping sum of nonnegative slacks equals zero); the city entering the depot has position n; no 2-cycles: a successor-closed set {i, nxt i} would have to contain all n cities; a nonempty successor-closed set contains every city (u-positions 1..n are all hit), so a proper subset has an arc leaving it; arcs inside S counted as the number of a in S with nxt a in S, strictly less than |S| by a strict-subset cardinality argument
summary:    The cut bundles 2-cycle rows x_ij + x_ji <= 1, lifted MTZ rows, depot-linked lower and upper bounds on u, and, for n >= 8, DFJ-style subtour rows sum of x inside S <= |S|-1 for small neighbour-based sets S of at most 6 cities. The proof turns a feasible point into a permutation nxt and shows u counts positions 1..n along the tour; the MTZ-type rows then follow by case analysis, and the set rows follow because a proper nonempty set is not successor-closed.
lines:      334 (proof part 295)
prover:     sonnet agent   source: tsp_sonnet_allemagne_20261121_181748_sonnet_agent   added: 2026-12-06
lemmas:
  def setFamily (p : Params) : Set (Finset (Fin p.n))
  def Cut (p : Params) (v : Vars p) : Prop
  lemma eq_zero_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
  lemma ex_one (h : Feasible p v) (i : Fin p.n) : ∃ j, v.x i j = 1
  lemma x_nxt (h : Feasible p v) (i : Fin p.n) : v.x i (nxt h i) = 1
  lemma x_eq (h : Feasible p v) (i j : Fin p.n)
  lemma nxt_ne (h : Feasible p v) (i : Fin p.n) : nxt h i ≠ i
  lemma nxt_inj (h : Feasible p v) : Function.Injective (nxt h)
  lemma nxt_bij (h : Feasible p v) : Function.Bijective (nxt h)
  lemma tele (h : Feasible p v)
  lemma u_nxt (h : Feasible p v) {i : Fin p.n} (hi : nxt h i ≠ depot p)
  lemma u_last (h : Feasible p v) {i : Fin p.n} (hi : nxt h i = depot p)
  lemma closed_card (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
  lemma inner_sum (h : Feasible p v) (S : Finset (Fin p.n)) (a : Fin p.n)
  lemma dfj (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
  lemma no2 (h : Feasible p v) (i : Fin p.n) : nxt h (nxt h i) ≠ i
  lemma nxt_prv (h : Feasible p v) (i : Fin p.n) : nxt h (prv h i) = i
  lemma x_eq' (h : Feasible p v) (i j : Fin p.n)
  lemma prv_ne (h : Feasible p v) (i : Fin p.n) : prv h i ≠ i
  lemma dl1 (h : Feasible p v) {i j : Fin p.n} (hi : i ≠ depot p) (hj : j ≠ depot p)
  lemma two_cyc (h : Feasible p v) (i j : Fin p.n) : v.x i j + v.x j i ≤ 1
  lemma lo_dep (h : Feasible p v) {j : Fin p.n} (hj : j ≠ depot p)
  lemma up_dep (h : Feasible p v) {j : Fin p.n} (hj : j ≠ depot p)
  lemma fam_card (p : Params) (S : Finset (Fin p.n)) (hS : S ∈ setFamily p)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Neighbour list of city index `i`: the 5 nearest other cities by `c i j + c j i` (stable sort, ties by index). -/
noncomputable def nbList (p : Params) (i : Fin p.n) : List (Fin p.n) :=
  (((List.finRange p.n).filter (fun j => decide (j ≠ i))).mergeSort
    (fun a b => decide (p.c i a + p.c a i ≤ p.c i b + p.c b i))).take 5

/-- The family of city sets S for which the Python code adds the row `sum_{a≠b in S} x[a,b] <= |S| - 1`. -/
def setFamily (p : Params) : Set (Finset (Fin p.n)) :=
  {S | ∃ i : Fin p.n,
    S = ({i, (nbList p i).getD 0 i, (nbList p i).getD 1 i} : Finset (Fin p.n)) ∨
    S = ({i, (nbList p i).getD 0 i, (nbList p i).getD 2 i} : Finset (Fin p.n)) ∨
    (∃ pa pb : ℕ, pa < pb ∧ pb < 5 ∧
      ((nbList p i).getD pb i ∈ nbList p ((nbList p i).getD pa i) ∨
       (nbList p i).getD pa i ∈ nbList p ((nbList p i).getD pb i)) ∧
      S = ({i, (nbList p i).getD pa i, (nbList p i).getD pb i} : Finset (Fin p.n))) ∨
    S = insert i ((nbList p i).take 3).toFinset ∨
    ((i.val + 1) % 2 = 0 ∧ S = insert i ((nbList p i).take 4).toFinset) ∨
    ((i.val + 1) % 3 = 0 ∧ S = insert i ((nbList p i).take 5).toFinset)}

/-- The cut: two-cycle rows, lifted MTZ rows, depot-linked bounds on u, and (for n ≥ 8) the set rows. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i ≠ j →
    v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j + ((p.n : ℤ) - 3) * v.x j i ≤ (p.n : ℤ) - 2) ∧
  (∀ j : Fin p.n, j ≠ depot p →
    v.u j ≥ 2 + ∑ k ∈ (Finset.univ.filter (fun k : Fin p.n => k ≠ depot p ∧ k ≠ j)), v.x k j
      + ((p.n : ℤ) - 3) * v.x j (depot p)) ∧
  (∀ j : Fin p.n, j ≠ depot p →
    v.u j ≤ (p.n : ℤ) - ∑ k ∈ (Finset.univ.filter (fun k : Fin p.n => k ≠ depot p ∧ k ≠ j)), v.x j k
      - ((p.n : ℤ) - 3) * v.x (depot p) j) ∧
  (8 ≤ p.n → ∀ S ∈ setFamily p,
    ∑ a ∈ S, ∑ b ∈ S.erase a, v.x a b ≤ (S.card : ℤ) - 1)

section Tour

variable {p : Params} {v : Vars p}

/-- In a 0/1 family that sums to 1, at most one entry is 1. -/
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

/-- The successor of `i` on the tour. -/
private noncomputable def nxt (h : Feasible p v) (i : Fin p.n) : Fin p.n := (ex_one h i).choose

private lemma x_nxt (h : Feasible p v) (i : Fin p.n) : v.x i (nxt h i) = 1 :=
  (ex_one h i).choose_spec

private lemma x_eq (h : Feasible p v) (i j : Fin p.n) :
    v.x i j = if j = nxt h i then 1 else 0 := by
  split_ifs with hj
  · rw [hj]; exact x_nxt h i
  · exact eq_zero_of_sum_one (f := fun k => v.x i k) (h.hx_bin i) (h.hout i) (Ne.symm hj)
      (x_nxt h i)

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

/-- Exact positions: `u` grows by one along every arc not entering the depot, and the city
entering the depot has position `n`. -/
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

/-- A nonempty set closed under the successor contains every city. -/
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
    ∑ b ∈ S.filter (fun b => b ≠ a), v.x a b = if nxt h a ∈ S then 1 else 0 := by
  simp_rw [x_eq h a]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_filter, nxt_ne h a]

/-- At most `|S| - 1` arcs inside a nonempty set of fewer than `n` cities. -/
private lemma dfj (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
    (hlt : S.card < p.n) :
    ∑ a ∈ S, ∑ b ∈ S.filter (fun b => b ≠ a), v.x a b ≤ (S.card : ℤ) - 1 := by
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

/-- The predecessor of `i` on the tour. -/
private noncomputable def prv (h : Feasible p v) (i : Fin p.n) : Fin p.n :=
  Function.surjInv (nxt_bij h).2 i

private lemma nxt_prv (h : Feasible p v) (i : Fin p.n) : nxt h (prv h i) = i :=
  Function.surjInv_eq (nxt_bij h).2 i

private lemma x_eq' (h : Feasible p v) (i j : Fin p.n) :
    v.x j i = if j = prv h i then 1 else 0 := by
  rw [x_eq h j i]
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

private lemma dl1 (h : Feasible p v) {i j : Fin p.n} (hi : i ≠ depot p) (hj : j ≠ depot p) :
    v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j + ((p.n : ℤ) - 3) * v.x j i ≤ (p.n : ℤ) - 2 := by
  have a1 := h.hu_lo i hi
  have a2 := h.hu_hi i hi
  have b1 := h.hu_lo j hj
  have b2 := h.hu_hi j hj
  rw [x_eq h i j, x_eq h j i]
  split_ifs with e1 e2 e2
  · exfalso; exact no2 h i (by rw [← e1, ← e2])
  · have := u_nxt h (show nxt h i ≠ depot p by rw [← e1]; exact hj)
    rw [← e1] at this; omega
  · have := u_nxt h (show nxt h j ≠ depot p by rw [← e2]; exact hi)
    rw [← e2] at this; omega
  · omega

private lemma two_cyc (h : Feasible p v) (i j : Fin p.n) : v.x i j + v.x j i ≤ 1 := by
  rw [x_eq h i j, x_eq h j i]
  split_ifs with e1 e2 e2
  · exfalso; exact no2 h i (by rw [← e1, ← e2])
  all_goals omega

private lemma lo_dep (h : Feasible p v) {j : Fin p.n} (hj : j ≠ depot p) :
    v.u j ≥ 2 + ∑ k ∈ (Finset.univ.filter (fun k : Fin p.n => k ≠ depot p ∧ k ≠ j)), v.x k j
      + ((p.n : ℤ) - 3) * v.x j (depot p) := by
  have hs : ∑ k ∈ (Finset.univ.filter (fun k : Fin p.n => k ≠ depot p ∧ k ≠ j)), v.x k j
      = if prv h j ≠ depot p then 1 else 0 := by
    simp_rw [x_eq' h j]
    rw [Finset.sum_ite_eq']
    simp [prv_ne h j]
  rw [hs, x_eq h j (depot p)]
  have a1 := h.hu_lo j hj
  have a2 := h.hu_hi j hj
  by_cases e : depot p = nxt h j
  · have hp : prv h j ≠ depot p := by
      intro e2
      apply no2 h j
      rw [← e, ← e2, nxt_prv]
    have := u_last h e.symm
    rw [if_pos e, if_pos hp]; omega
  · rw [if_neg e]
    by_cases hp : prv h j ≠ depot p
    · have hu := u_nxt h (show nxt h (prv h j) ≠ depot p by rw [nxt_prv]; exact hj)
      rw [nxt_prv] at hu
      have := h.hu_lo _ hp
      rw [if_pos hp]; omega
    · rw [if_neg hp]; omega

private lemma up_dep (h : Feasible p v) {j : Fin p.n} (hj : j ≠ depot p) :
    v.u j ≤ (p.n : ℤ) - ∑ k ∈ (Finset.univ.filter (fun k : Fin p.n => k ≠ depot p ∧ k ≠ j)), v.x j k
      - ((p.n : ℤ) - 3) * v.x (depot p) j := by
  have hs : ∑ k ∈ (Finset.univ.filter (fun k : Fin p.n => k ≠ depot p ∧ k ≠ j)), v.x j k
      = if nxt h j ≠ depot p then 1 else 0 := by
    simp_rw [x_eq h j]
    rw [Finset.sum_ite_eq']
    simp [nxt_ne h j]
  rw [hs, x_eq h (depot p) j]
  have a1 := h.hu_lo j hj
  have a2 := h.hu_hi j hj
  by_cases e : j = nxt h (depot p)
  · have hp : nxt h j ≠ depot p := by
      intro e2
      exact no2 h (depot p) (by rw [← e, e2])
    have hu := u_nxt h (show nxt h (depot p) ≠ depot p by rw [← e]; exact hj)
    rw [← e, h.hu_depot] at hu
    rw [if_pos e, if_pos hp]; omega
  · rw [if_neg e]
    by_cases hp : nxt h j ≠ depot p
    · have hu := u_nxt h hp
      have := h.hu_hi _ hp
      rw [if_pos hp]; omega
    · rw [if_neg hp]; omega

end Tour

private lemma fam_card (p : Params) (S : Finset (Fin p.n)) (hS : S ∈ setFamily p) :
    S.Nonempty ∧ S.card ≤ 6 := by
  have ins : ∀ (i : Fin p.n) (L : List (Fin p.n)) (k : ℕ),
      (insert i (L.take k).toFinset).card ≤ k + 1 := fun i L k =>
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((List.toFinset_card_le _).trans (List.length_take_le _ _)) 1)
  obtain ⟨i, h1 | h2 | ⟨pa, pb, _, _, _, h3⟩ | h4 | ⟨_, h5⟩ | ⟨_, h6⟩⟩ := hS
  · subst h1; exact ⟨⟨i, by simp⟩, Finset.card_le_three.trans (by norm_num)⟩
  · subst h2; exact ⟨⟨i, by simp⟩, Finset.card_le_three.trans (by norm_num)⟩
  · subst h3; exact ⟨⟨i, by simp⟩, Finset.card_le_three.trans (by norm_num)⟩
  · subst h4; exact ⟨⟨i, by simp⟩, (ins i _ 3).trans (by norm_num)⟩
  · subst h5; exact ⟨⟨i, by simp⟩, (ins i _ 4).trans (by norm_num)⟩
  · subst h6; exact ⟨⟨i, by simp⟩, (ins i _ 5).trans (by norm_num)⟩

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  refine ⟨fun i j _ => two_cyc h i j, fun i j hi hj _ => dl1 h hi hj,
    fun j hj => lo_dep h hj, fun j hj => up_dep h hj, fun h8 S hS => ?_⟩
  obtain ⟨hne, hc⟩ := fam_card p S hS
  have := dfj h S hne (by omega)
  rw [Finset.sum_congr rfl (fun a _ => by rw [← Finset.filter_ne' S a])]
  simpa using this
