/- LIBRARY LABELS
name:       tsp_muse-spark-1.3-contributor-sample_kamiche_20261122_165810_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_muse-spark-1.3-contributor-sample_kamiche_20261122_165810_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       DFJ subtour elimination restricted to nearest-neighbour clusters: any feasible tour must leave and re-enter every proper subset S, so sum_{i in S,j in S} x[i,j] <= |S|-1 is valid for all instances; the MTZ LP is essentially the assignment relaxation and on Euclidean instances its cheapest fractional subtours are 2-,3-,4-,5-cycles among geographically close cities, so forbidding only those sets sel...
families:   subtour on node sets; 2-cycle elimination
labels:     subtour elimination on node sets (Dantzig-Fulkerson-Johnson) for nearest-neighbour clusters of size 3, 4, 5; 2-cycle elimination x_ij + x_ji <= 1 on nearest neighbours; nearest-neighbour cluster cuts
techniques: a binary row summing to 1 has exactly one nonzero entry, so each city has a unique successor; successor map is injective because each column sums to 1, hence bijective on a finite set; MTZ position variables telescope: summing slack u(next i) - u i - 1 over all cities forces every non-depot arc to increase u by exactly 1; the arc into the depot leaves from the city with u = n; a proper nonempty node subset closed under successor must contain the depot and all n positions, so has at least n elements; a proper subset is therefore not closed, so some city's successor leaves the set and arcs inside S number at most |S|-1; inner sum of x over S minus a equals the indicator that the successor of a lies in S; 2-cycle cut is the DFJ cut on the pair {i,j}
summary:    The cut states that arcs inside each nearest-neighbour cluster of 3 to 5 cities number at most cluster size minus 1, and that x_ij + x_ji <= 1 for the 5 nearest neighbours j of i. The proof derives a successor permutation from the assignment constraints and shows via MTZ telescoping that it is a single tour through all n positions, so no proper subset is closed, which gives the general subtour bound that is then applied to the clusters and to pairs.
lines:      221 (proof part 197)
prover:     sonnet agent   source: tsp_muse-spark-1.3-contributor-sample_kamiche_20261122_165810_sonnet_agent   added: 2026-11-30
lemmas:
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
  lemma mem_nbrs {p : Params} {i j : Fin p.n} (hj : j ∈ nbrs p i) : j ≠ i
  lemma pair_le (h : Feasible p v) {i j : Fin p.n} (hij : i ≠ j)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

open Classical in
/-- Neighbours of city `i` (all `j ≠ i`), stably sorted by `c i j`, ties broken by smaller index, as Python's `sorted`. -/
noncomputable def nbrs (p : Params) (i : Fin p.n) : List (Fin p.n) :=
  List.insertionSort (fun a b => p.c i a ≤ p.c i b)
    ((List.finRange p.n).filter (fun j => decide (j ≠ i)))

/-- The cluster `{i} ∪ first (k-1) nearest neighbours of i`. -/
noncomputable def clusterSet (p : Params) (i : Fin p.n) (k : ℕ) : Finset (Fin p.n) :=
  insert i (((nbrs p i).take (k - 1)).toFinset)

/-- The nearest-neighbour 2-cycle cuts and the 3-, 4-, 5-cluster subtour elimination cuts. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i : Fin p.n, 2 < p.n → ∀ j ∈ (nbrs p i).take 5, v.x i j + v.x j i ≤ 1) ∧
  (∀ i : Fin p.n, ∀ k : ℕ, (k = 3 ∨ k = 4 ∨ k = 5) → k < p.n →
    ∑ a ∈ clusterSet p i k, ∑ b ∈ (clusterSet p i k).erase a, v.x a b
      ≤ ((clusterSet p i k).card : ℤ) - 1)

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

private lemma inner_sum (h : Feasible p v) (S : Finset (Fin p.n)) (a : Fin p.n) :
    ∑ b ∈ S.erase a, v.x a b = if nxt h a ∈ S then 1 else 0 := by
  simp_rw [x_eq h a]
  rw [Finset.sum_ite_eq']
  by_cases hm : nxt h a ∈ S
  · simp [Finset.mem_erase, nxt_ne h a, hm]
  · simp [hm]

private lemma dfj (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
    (hlt : S.card < p.n) :
    ∑ a ∈ S, ∑ b ∈ S.erase a, v.x a b ≤ (S.card : ℤ) - 1 := by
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

private lemma mem_nbrs {p : Params} {i j : Fin p.n} (hj : j ∈ nbrs p i) : j ≠ i := by
  classical
  unfold nbrs at hj
  have := (List.perm_insertionSort (fun a b => p.c i a ≤ p.c i b)
    ((List.finRange p.n).filter (fun j => decide (j ≠ i)))).mem_iff.1 hj
  simpa using this

private lemma pair_le (h : Feasible p v) {i j : Fin p.n} (hij : i ≠ j) :
    v.x i j + v.x j i ≤ 1 := by
  have := dfj h {i, j} ⟨i, by simp⟩ (by rw [Finset.card_pair hij]; have := p.hn; omega)
  have e1 : ({i, j} : Finset (Fin p.n)).erase i = {j} := by
    ext t; simp only [mem_erase, mem_insert, mem_singleton]; constructor
    · rintro ⟨h1, h2 | h2⟩ <;> [exact absurd h2 h1; exact h2]
    · rintro rfl; exact ⟨Ne.symm hij, Or.inr rfl⟩
  have e2 : ({i, j} : Finset (Fin p.n)).erase j = {i} := by
    ext t; simp only [mem_erase, mem_insert, mem_singleton]; constructor
    · rintro ⟨h1, h2 | h2⟩ <;> [exact h2; exact absurd h2 h1]
    · rintro rfl; exact ⟨hij, Or.inl rfl⟩
  rw [Finset.sum_pair hij, e1, e2] at this
  simp only [Finset.sum_singleton, Finset.card_pair hij] at this
  push_cast at this
  omega

end Tour

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have h : Feasible p v := h
  refine ⟨fun i _ j hj => pair_le h (mem_nbrs (List.mem_of_mem_take hj)).symm, ?_⟩
  intro i k hk hkn
  have hcard : (clusterSet p i k).card ≤ k := by
    unfold clusterSet
    refine (Finset.card_insert_le _ _).trans ?_
    have h1 := List.toFinset_card_le ((nbrs p i).take (k - 1))
    have h2 : ((nbrs p i).take (k - 1)).length ≤ k - 1 := by simp
    omega
  exact dfj h _ ⟨i, by simp [clusterSet]⟩ (by omega)
