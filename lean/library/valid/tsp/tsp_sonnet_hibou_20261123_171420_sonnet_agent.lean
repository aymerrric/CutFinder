/- LIBRARY LABELS
name:       tsp_sonnet_hibou_20261123_171420_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_sonnet_hibou_20261123_171420_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Parent 2 (fitness 27.18) is the stronger parent, so keep its structure: nearest-neighbour cluster SECs of sizes 3..9, 2-cycle rows for the 3 nearest neighbours, and the depot-linked u bounds. From Parent 1, add a few triple rows built from the nearest neighbours, which are the 3-city SECs with sum <= 2. Because Parent 2 already contains the size-3 cluster (i plus its 2 nearest), only the (i, order...
families:   2-cycle elimination; subtour on node sets; subtour on 3 nodes; depot position bounds
labels:     2-cycle elimination; subtour elimination on node sets (DFJ); cluster subtour elimination on nearest-neighbour sets; triple subtour elimination (3-node SEC); depot-linked MTZ bounds on position variables
techniques: each city has exactly one successor, defining a successor function nxt from the row-sum-equals-1 constraints; sum of binaries equal to 1 has one nonzero term; successor map is injective via column-sum constraints and hence bijective on a finite set; MTZ positions increase by exactly 1 along each arc not entering the depot, via telescoping sum of nonnegative slacks equal to zero; the city preceding the depot has position n; a successor-closed nonempty node set contains the depot and has at least n cities, by walking positions 1..n; a proper nonempty subset S has an arc leaving it, so arcs inside S number at most |S|-1; the 2-cycle bound follows from a closed pair of cities having fewer than n elements
summary:    The cut combines 2-cycle rows on nearest neighbours, subtour elimination constraints on nearest-neighbour clusters of size up to 9 and on triples, and depot-linked lower and upper bounds on the MTZ position variables u. The proof turns the feasible point into a successor bijection, shows by telescoping that u increases by 1 along the tour from the depot (u=1) to n, deduces that any successor-closed set has at least n nodes so every proper subset has an exiting arc, and finally checks the u bounds by case analysis on whether the successor is the depot.
lines:      292 (proof part 262)
prover:     sonnet agent   source: tsp_sonnet_hibou_20261123_171420_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  def arcSum (p : Params) (v : Vars p) (S : Finset (Fin p.n)) : ℤ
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
  def subSum (p : Params) (v : Vars p) (S : Finset (Fin p.n)) : ℤ
  lemma inner_sum (h : Feasible p v) (S : Finset (Fin p.n)) (a : Fin p.n)
  lemma dfj (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
  lemma arcSum_eq (S : Finset (Fin p.n)) : arcSum p v S = subSum p v S
  lemma arcSum_le (h : Feasible p v) (S : Finset (Fin p.n)) (k : ℕ) (hne : S.Nonempty)
  lemma no2 (h : Feasible p v) (i : Fin p.n) : nxt h (nxt h i) ≠ i
  lemma x_one (h : Feasible p v) {i j : Fin p.n} (e : nxt h i = j) : v.x i j = 1
  lemma x_zero (h : Feasible p v) {i j : Fin p.n} (e : nxt h i ≠ j) : v.x i j = 0
  lemma two_cyc (h : Feasible p v) (i j : Fin p.n) : v.x i j + v.x j i ≤ 1
  lemma card_ins {α : Type} [DecidableEq α] (a : α) (s : Finset α) (k : ℕ)
  lemma card_sing {α : Type} (a : α) : ({a} : Finset α).card ≤ 1 := by simp
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

open Classical in
/-- Neighbours of `i` sorted (stably, ties by index) by `c i t + c t i`, as Python's `sorted` does. -/
noncomputable def nnOrder (p : Params) (i : Fin p.n) : List (Fin p.n) :=
  List.insertionSort (fun a b : Fin p.n => p.c i a + p.c a i ≤ p.c i b + p.c b i)
    ((List.finRange p.n).filter (fun t => decide (t ≠ i)))

/-- The cut: 2-cycle rows, cluster SECs, triple SECs, and depot-linked bounds on `u`. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i : Fin p.n, ∀ j ∈ (nnOrder p i).take 3, v.x i j + v.x j i ≤ 1) ∧
  (∀ i : Fin p.n, ∀ k : ℕ, 2 ≤ k → k ≤ 8 → k + 1 < p.n →
    ∑ a ∈ insert i ((nnOrder p i).take k).toFinset,
      ∑ b ∈ insert i ((nnOrder p i).take k).toFinset,
        (if a ≠ b then v.x a b else 0)
      ≤ ((insert i ((nnOrder p i).take k).toFinset).card : ℤ) - 1) ∧
  (4 < p.n → ∀ i : Fin p.n, ∀ pq ∈ [((0 : ℕ), (2 : ℕ)), (1, 2)],
    ∑ a ∈ ({i, (nnOrder p i).getD pq.1 i, (nnOrder p i).getD pq.2 i} : Finset (Fin p.n)),
      ∑ b ∈ ({i, (nnOrder p i).getD pq.1 i, (nnOrder p i).getD pq.2 i} : Finset (Fin p.n)),
        (if a ≠ b then v.x a b else 0)
      ≤ 2) ∧
  (∀ i : Fin p.n, i ≠ depot p →
    v.u i ≥ 2 + ((p.n : ℤ) - 2) * v.x i (depot p) ∧
    v.u i ≤ (p.n : ℤ) - ((p.n : ℤ) - 2) * v.x (depot p) i)

/-- Sum of `x a b` over ordered pairs `a ≠ b` inside `S`. -/
def arcSum (p : Params) (v : Vars p) (S : Finset (Fin p.n)) : ℤ :=
  ∑ a ∈ S, ∑ b ∈ S, if a ≠ b then v.x a b else 0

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

/-- Sum of `x s t` over ordered pairs of distinct cities in `S`. -/
private def subSum (p : Params) (v : Vars p) (S : Finset (Fin p.n)) : ℤ :=
  ∑ s ∈ S, ∑ t ∈ S.erase s, v.x s t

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

private lemma arcSum_eq (S : Finset (Fin p.n)) : arcSum p v S = subSum p v S := by
  unfold arcSum subSum
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext b
  simp [Finset.mem_erase, eq_comm, and_comm]

private lemma arcSum_le (h : Feasible p v) (S : Finset (Fin p.n)) (k : ℕ) (hne : S.Nonempty)
    (hk : S.card ≤ k) (hkn : k < p.n) : arcSum p v S ≤ (k : ℤ) - 1 := by
  rw [arcSum_eq]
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

private lemma x_one (h : Feasible p v) {i j : Fin p.n} (e : nxt h i = j) : v.x i j = 1 := by
  rw [x_eq h]; simp [e]

private lemma x_zero (h : Feasible p v) {i j : Fin p.n} (e : nxt h i ≠ j) : v.x i j = 0 := by
  rw [x_eq h]; simp [Ne.symm e]

private lemma two_cyc (h : Feasible p v) (i j : Fin p.n) : v.x i j + v.x j i ≤ 1 := by
  by_cases h1 : nxt h i = j
  · have hn2 : nxt h j ≠ i := by rw [← h1]; exact no2 h i
    rw [x_one h h1, x_zero h hn2]; norm_num
  · rw [x_zero h h1]
    rcases h.hx_bin j i with e | e <;> rw [e] <;> norm_num

end Tour

private lemma card_ins {α : Type} [DecidableEq α] (a : α) (s : Finset α) (k : ℕ)
    (h : s.card ≤ k) : (insert a s).card ≤ k + 1 :=
  (Finset.card_insert_le _ _).trans (by omega)

private lemma card_sing {α : Type} (a : α) : ({a} : Finset α).card ≤ 1 := by simp

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  change Feasible p v at h
  have hn := p.hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j _
    exact two_cyc h i j
  · intro i k _ _ hk
    have hcard : (insert i ((nnOrder p i).take k).toFinset).card ≤ k + 1 := by
      calc (insert i ((nnOrder p i).take k).toFinset).card
          ≤ ((nnOrder p i).take k).toFinset.card + 1 := Finset.card_insert_le _ _
        _ ≤ ((nnOrder p i).take k).length + 1 := by
            have := List.toFinset_card_le ((nnOrder p i).take k)
            omega
        _ ≤ k + 1 := by
            have := List.length_take_le k (nnOrder p i)
            omega
    have := dfj h (insert i ((nnOrder p i).take k).toFinset) ⟨i, by simp⟩ (by omega)
    rw [← arcSum_eq] at this
    exact this
  · intro hn4 i pq _
    have h1 : arcSum p v {i, (nnOrder p i).getD pq.1 i, (nnOrder p i).getD pq.2 i} ≤ 2 := by
      have := arcSum_le h {i, (nnOrder p i).getD pq.1 i, (nnOrder p i).getD pq.2 i} 3
        ⟨i, by simp⟩ (card_ins _ _ 2 (card_ins _ _ 1 (card_sing _))) (by omega)
      omega
    exact h1
  · intro i hi
    have hlo := h.hu_lo i hi
    have hhi := h.hu_hi i hi
    have hD2 : v.u (nxt h (depot p)) = 2 := by
      have := u_nxt h (i := depot p) (nxt_ne h _)
      rw [h.hu_depot] at this; omega
    constructor
    · by_cases h2 : nxt h i = depot p
      · rw [x_one h h2]
        have := u_last h h2
        omega
      · rw [x_zero h h2]
        omega
    · by_cases h1 : nxt h (depot p) = i
      · rw [x_one h h1]
        rw [h1] at hD2
        omega
      · rw [x_zero h h1]
        omega

end EvoCut.Tsp.CutProof
