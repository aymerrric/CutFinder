/- LIBRARY LABELS
name:       tsp_muse-spark-1.3-contributor-recall_autruche_20261122_172831_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_muse-spark-1.3-contributor-recall_autruche_20261122_172831_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The Dantzig-Fulkerson-Johnson subtour inequalities state that any Hamiltonian cycle must leave every proper subset S and re-enter it, so it can use at most |S|-1 internal arcs: sum_{i,j in S} x[i,j] <= |S|-1. For |S|=2 this is x[i,j]+x[j,i] <= 1 and for |S|=3 this is the sum of the 6 internal arcs <= 2, which cuts off the fractional 2-cycles and directed 3-cycles that dominate the assignment/MTZ L...
families:   2-cycle elimination; subtour on 3 nodes; subtour on node sets; degree rows
labels:     2-cycle elimination (pair subtour inequalities); 3-cycle elimination (triple subtour inequalities on node sets of size 3); subtour elimination on nearest-neighbour node sets; degree-based assignment constraints x(i,a)+x(i,b) <= 1
techniques: sum of binaries equal to 1 has one nonzero term; each city has a unique successor defined by its outgoing arc equal to 1; successor map is injective hence bijective since each city has in-degree 1; MTZ positions increase by exactly 1 along each arc not entering the depot (telescoping sum of nonnegative slacks equals zero); a successor-closed nonempty node set must contain the depot and have cardinality at least n; no 2-cycle or 3-cycle in successor map since closed set of size at most 3 is smaller than n; case analysis on which outgoing arc is used by each of three nodes to rule out 3 arcs among a triple; distinct elements of the nearest-neighbour list are distinct from i via nodup and membership in filtered sorted list
summary:    The cut says that for each city i and any two of its nearest neighbours a, b, the pair arcs satisfy x_ia+x_ai <= 1 and the three-node arc sum over {i,a,b} is at most 2, i.e. no 2- or 3-cycles occur. The proof builds the successor function from the binary out-degree constraints, shows it is a bijection and that MTZ positions telescope so any successor-closed set has at least n nodes, then forbids 2- and 3-cycles and bounds the triple sum by a case split on outgoing arcs, with the neighbour list shown nodup and excluding i.
lines:      268 (proof part 243)
prover:     sonnet agent   source: tsp_muse-spark-1.3-contributor-recall_autruche_20261122_172831_sonnet_agent   added: 2026-11-30
lemmas:
  def K0 (p : Params) : ℕ := if 10 < p.n then 10 else p.n - 1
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
  lemma no2 (h : Feasible p v) (i : Fin p.n) : nxt h (nxt h i) ≠ i
  lemma no3 (h : Feasible p v) (i : Fin p.n) : nxt h (nxt h (nxt h i)) ≠ i
  lemma nxt_of (h : Feasible p v) {i j : Fin p.n} (hx : v.x i j = 1) : nxt h i = j
  lemma succ_le (h : Feasible p v) (a b d : Fin p.n) (hbd : b ≠ d)
  lemma pair_le (h : Feasible p v) (a b : Fin p.n) : v.x a b + v.x b a ≤ 1
  lemma triple_le (h : Feasible p v) (a b d : Fin p.n) (hab : a ≠ b) (had : a ≠ d)
  lemma neigh_ne (p : Params) (i j : Fin p.n) (hj : j ∈ neigh p i) : j ≠ i
  lemma neigh_nodup (p : Params) (i : Fin p.n) : (neigh p i).Nodup
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Number of neighbours kept per city: `K0 = K` if `K < n`, else `n - 1`, with `K = 10`. -/
def K0 (p : Params) : ℕ := if 10 < p.n then 10 else p.n - 1

open Classical in
/-- The `K0` nearest other cities to `i` by `c i ·`, using a stable sort that keeps index order on ties, like Python's `sorted`. -/
noncomputable def neigh (p : Params) (i : Fin p.n) : List (Fin p.n) :=
  (((List.finRange p.n).filter (fun j => decide (j ≠ i))).mergeSort
    (fun a b => decide (p.c i a ≤ p.c i b))).take (K0 p)

/-- The pair and triple subtour inequalities over the nearest-neighbour sets. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (2 < p.n → ∀ i : Fin p.n, ∀ j ∈ neigh p i, v.x i j + v.x j i ≤ 1) ∧
  (3 < p.n → ∀ i : Fin p.n, ∀ a bb : ℕ, ∀ (hab : a < bb) (hb : bb < (neigh p i).length),
    v.x i ((neigh p i)[a]'(by omega)) + v.x ((neigh p i)[a]'(by omega)) i
    + v.x i ((neigh p i)[bb]'hb) + v.x ((neigh p i)[bb]'hb) i
    + v.x ((neigh p i)[a]'(by omega)) ((neigh p i)[bb]'hb)
    + v.x ((neigh p i)[bb]'hb) ((neigh p i)[a]'(by omega)) ≤ 2)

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

private lemma no3 (h : Feasible p v) (i : Fin p.n) : nxt h (nxt h (nxt h i)) ≠ i := by
  intro e
  have hcl : ∀ a ∈ ({i, nxt h i, nxt h (nxt h i)} : Finset (Fin p.n)),
      nxt h a ∈ ({i, nxt h i, nxt h (nxt h i)} : Finset _) := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha ⊢
    rcases ha with rfl | rfl | rfl
    · right; left; rfl
    · right; right; rfl
    · left; exact e
  have := closed_card h _ ⟨i, by simp⟩ hcl
  have h2 : ({i, nxt h i, nxt h (nxt h i)} : Finset (Fin p.n)).card ≤ 3 := Finset.card_le_three
  have := p.hn
  omega

private lemma nxt_of (h : Feasible p v) {i j : Fin p.n} (hx : v.x i j = 1) : nxt h i = j := by
  by_contra hne
  have := x_eq h i j
  rw [if_neg (Ne.symm hne)] at this
  omega

private lemma succ_le (h : Feasible p v) (a b d : Fin p.n) (hbd : b ≠ d) :
    v.x a b + v.x a d ≤ 1 := by
  rcases h.hx_bin a b with h1 | h1
  · rcases h.hx_bin a d with h2 | h2 <;> omega
  · have := eq_zero_of_sum_one (f := fun k => v.x a k) (h.hx_bin a) (h.hout a) hbd h1
    simp only at this
    omega

private lemma pair_le (h : Feasible p v) (a b : Fin p.n) : v.x a b + v.x b a ≤ 1 := by
  rcases h.hx_bin a b with h1 | h1
  · rcases h.hx_bin b a with h2 | h2 <;> omega
  · rcases h.hx_bin b a with h2 | h2
    · omega
    · exact absurd (by rw [nxt_of h h1, nxt_of h h2] : nxt h (nxt h a) = a) (no2 h a)

private lemma triple_le (h : Feasible p v) (a b d : Fin p.n) (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) :
    v.x a b + v.x b a + v.x a d + v.x d a + v.x b d + v.x d b ≤ 2 := by
  have sa := succ_le h a b d hbd
  have sb := succ_le h b a d had
  have sd := succ_le h d a b hab
  by_contra hcon
  have ea : v.x a b = 1 ∨ v.x a d = 1 := by
    rcases h.hx_bin a b with h1 | h1 <;> rcases h.hx_bin a d with h2 | h2 <;>
      first | omega | tauto
  have eb : v.x b a = 1 ∨ v.x b d = 1 := by
    rcases h.hx_bin b a with h1 | h1 <;> rcases h.hx_bin b d with h2 | h2 <;>
      first | omega | tauto
  have ed : v.x d a = 1 ∨ v.x d b = 1 := by
    rcases h.hx_bin d a with h1 | h1 <;> rcases h.hx_bin d b with h2 | h2 <;>
      first | omega | tauto
  rcases ea with ea | ea <;> rcases eb with eb | eb <;> rcases ed with ed | ed <;>
    have ea' := nxt_of h ea <;> have eb' := nxt_of h eb <;> have ed' := nxt_of h ed
  · exact no2 h a (by rw [ea', eb'])
  · exact no2 h a (by rw [ea', eb'])
  · exact no3 h a (by rw [ea', eb', ed'])
  · exact no2 h b (by rw [eb', ed'])
  · exact no2 h a (by rw [ea', ed'])
  · exact no3 h a (by rw [ea', ed', eb'])
  · exact no2 h a (by rw [ea', ed'])
  · exact no2 h b (by rw [eb', ed'])

end Tour

private lemma neigh_ne (p : Params) (i j : Fin p.n) (hj : j ∈ neigh p i) : j ≠ i := by
  classical
  unfold neigh at hj
  have h1 := List.take_subset _ _ hj
  have h2 := (List.mergeSort_perm _ _).mem_iff.1 h1
  simpa using h2

private lemma neigh_nodup (p : Params) (i : Fin p.n) : (neigh p i).Nodup := by
  classical
  unfold neigh
  refine List.Nodup.sublist (List.take_sublist _ _) ?_
  refine (List.mergeSort_perm _ _).nodup_iff.2 ?_
  exact (List.nodup_finRange p.n).filter _

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  refine ⟨fun _ i j _ => pair_le h i j, fun _ i a bb hab hb => ?_⟩
  have hnd := neigh_nodup p i
  have ha : a < (neigh p i).length := by omega
  have h1 := neigh_ne p i _ (List.getElem_mem ha)
  have h2 := neigh_ne p i _ (List.getElem_mem hb)
  have h3 : (neigh p i)[a] ≠ (neigh p i)[bb] := by
    intro e
    have := (List.Nodup.getElem_inj_iff hnd).1 e
    omega
  have := triple_le h i ((neigh p i)[a]) ((neigh p i)[bb]) (Ne.symm h1) (Ne.symm h2) h3
  linarith
