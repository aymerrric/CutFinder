/- LIBRARY LABELS
name:       tsp_sonnet_hibou_20261122_152711_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_sonnet_hibou_20261122_152711_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Keep the parent's rows (2-cycle, triple, quad, 5-set, 6-set and 7-set subtour rows on nearest-neighbour clusters, lifted MTZ rows on neighbour pairs, depot bounds, and the sum of u). Add one more sparse family: an 8-city subtour row x(S) <= 7 for each city and its 7 nearest neighbours, guarded by n >= 9. This adds n rows. The rows are valid because a Hamiltonian cycle has at most |S|-1 arcs inside...
families:   2-cycle elimination; subtour on node sets; lifted MTZ; depot position bounds; sum of positions
labels:     2-cycle elimination on nearest neighbours; subtour elimination on small node sets (DFJ); nearest-neighbour clique subtour cuts; lifted MTZ (Desrochers-Laporte) arc constraints for neighbour pairs; MTZ position bounds linked to depot arcs; position sum equality (sum of u = n(n+1)/2)
techniques: sum of binaries equal to 1 has one nonzero term, so each city has a unique successor nxt; successor map is injective hence bijective (a tour enters each city exactly once); MTZ positions increase by 1 along each arc except the arc returning to the depot, proved via a telescoping sum of nonnegative slacks equal to zero; a successor-closed node set contains the depot and has all n positions so its cardinality is at least n; DFJ bound: arc sum inside a proper nonempty subset S is at most |S|-1, via a strict subset of nodes whose successor stays in S; arcSum equals subSum over ordered distinct pairs, and the bound extends to |S| ≤ k < n by monotonicity; no 2-cycles: nxt(nxt i) ≠ i because {i, nxt i} would be a closed set of size 2 < n; case analysis on whether i->j or j->i is the tour arc, using position increments to check the lifted MTZ and depot-bound inequalities
summary:    The cut collects valid inequalities for a TSP with MTZ position variables when n ≥ 7: 2-cycle bans and subtour elimination on sets built from each city's nearest neighbours (sizes 3 to 8), lifted MTZ constraints for neighbour pairs, depot-linked bounds on positions, and the sum of positions equal to n(n+1)/2. The proof extracts the successor function from the binary out-degree equalities, shows it is a bijection with positions increasing by 1 except into the depot, and derives the subtour bounds from closed-set cardinality. The MTZ, depot and position-sum cuts then follow by case analysis on t
lines:      441 (proof part 394)
prover:     sonnet agent   source: tsp_sonnet_hibou_20261122_152711_sonnet_agent   added: 2026-12-06
lemmas:
  def arcSum (p : Params) (v : Vars p) (S : Finset (Fin p.n)) : ℤ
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
  lemma u_hall (h : Feasible p v) : ∀ t : ℕ, t < p.n → ∃ a, v.u a = (t : ℤ) + 1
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
  lemma dl_cut (h : Feasible p v) (i j : Fin p.n) (hi : i ≠ depot p) (hj : j ≠ depot p)
  lemma depot_cuts (h : Feasible p v) (i : Fin p.n) (hi : i ≠ depot p)
  lemma sum_u (h : Feasible p v) : ∑ i, v.u i = ((p.n * (p.n + 1) / 2 : ℕ) : ℤ)
  lemma mem_nbList (p : Params) (lo : ℕ) (i j : Fin p.n) (hj : j ∈ nbList p lo i)
  lemma card_ins {α : Type} [DecidableEq α] (a : α) (s : Finset α) (k : ℕ)
  lemma card_sing {α : Type} (a : α) : ({a} : Finset α).card ≤ 1 := by simp
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Neighbours of `i` (indices `≥ lo`, other than `i`), stably sorted by `c i j + c j i`, as Python's `sorted` does. -/
noncomputable def nbList (p : Params) (lo : ℕ) (i : Fin p.n) : List (Fin p.n) :=
  open Classical in
  ((List.finRange p.n).filter (fun j => decide (j ≠ i ∧ lo ≤ j.val))).mergeSort
    (fun a b => decide (p.c i a + p.c a i ≤ p.c i b + p.c b i))

/-- The k-th nearest neighbour `nb[k]` of `i` among all cities (default `i`, never used when the guards hold). -/
noncomputable def nbk (p : Params) (i : Fin p.n) (k : ℕ) : Fin p.n :=
  (nbList p 0 i).getD k i

/-- Sum of `x a b` over ordered pairs `a ≠ b` inside `S`. -/
def arcSum (p : Params) (v : Vars p) (S : Finset (Fin p.n)) : ℤ :=
  ∑ a ∈ S, ∑ b ∈ S, if a ≠ b then v.x a b else 0

/-- The cut: all constraints added by the Python code (all inside `if n >= 7`). -/
def Cut (p : Params) (v : Vars p) : Prop :=
  7 ≤ p.n →
    (∀ i : Fin p.n, ∀ j ∈ (nbList p 0 i).take 6, v.x i j + v.x j i ≤ 1) ∧
    (∀ i : Fin p.n, ∀ a < 4, ∀ b < 4, a < b →
      arcSum p v {i, nbk p i a, nbk p i b} ≤ 2) ∧
    (∀ i : Fin p.n,
      arcSum p v {i, nbk p i 0, nbk p i 1, nbk p i 2} ≤ 3 ∧
      arcSum p v {i, nbk p i 0, nbk p i 1, nbk p i 3} ≤ 3) ∧
    (∀ i : Fin p.n,
      arcSum p v {i, nbk p i 0, nbk p i 1, nbk p i 2, nbk p i 3} ≤ 4) ∧
    (∀ i : Fin p.n,
      arcSum p v {i, nbk p i 0, nbk p i 1, nbk p i 2, nbk p i 3, nbk p i 4} ≤ 5) ∧
    (8 ≤ p.n → ∀ i : Fin p.n,
      arcSum p v {i, nbk p i 0, nbk p i 1, nbk p i 2, nbk p i 3, nbk p i 4, nbk p i 5} ≤ 6) ∧
    (9 ≤ p.n → ∀ i : Fin p.n,
      arcSum p v {i, nbk p i 0, nbk p i 1, nbk p i 2, nbk p i 3, nbk p i 4, nbk p i 5,
        nbk p i 6} ≤ 7) ∧
    (∀ i : Fin p.n, i ≠ depot p → ∀ j ∈ (nbList p 1 i).take 4,
      (v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j + ((p.n : ℤ) - 3) * v.x j i ≤ (p.n : ℤ) - 2) ∧
      (v.u j - v.u i + ((p.n : ℤ) - 1) * v.x j i + ((p.n : ℤ) - 3) * v.x i j ≤ (p.n : ℤ) - 2)) ∧
    (∀ j : Fin p.n, j ≠ depot p →
      (v.u j ≥ 3 - v.x (depot p) j + ((p.n : ℤ) - 3) * v.x j (depot p)) ∧
      (v.u j ≤ (p.n : ℤ) - 1 + v.x j (depot p) - ((p.n : ℤ) - 3) * v.x (depot p) j)) ∧
    (∑ i : Fin p.n, v.u i = ((p.n * (p.n + 1) / 2 : ℕ) : ℤ))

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

private lemma u_hall (h : Feasible p v) : ∀ t : ℕ, t < p.n → ∃ a, v.u a = (t : ℤ) + 1 := by
  intro t
  induction t with
  | zero => intro _; exact ⟨depot p, by rw [h.hu_depot]; simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨a, hua⟩ := ih (by omega)
    have hna : nxt h a ≠ depot p := by
      intro e; have := u_last h e; omega
    refine ⟨nxt h a, ?_⟩
    rw [u_nxt h hna, hua]; push_cast; ring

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

private lemma dl_cut (h : Feasible p v) (i j : Fin p.n) (hi : i ≠ depot p) (hj : j ≠ depot p) :
    v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j + ((p.n : ℤ) - 3) * v.x j i ≤ (p.n : ℤ) - 2 := by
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

private lemma depot_cuts (h : Feasible p v) (i : Fin p.n) (hi : i ≠ depot p) :
    (v.u i ≥ 3 - v.x (depot p) i + ((p.n : ℤ) - 3) * v.x i (depot p)) ∧
    (v.u i ≤ (p.n : ℤ) - 1 + v.x i (depot p) - ((p.n : ℤ) - 3) * v.x (depot p) i) := by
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
    obtain ⟨q, hqk⟩ := (nxt_bij h).2 i
    have hq : q ≠ depot p := by
      intro e2
      apply e
      rw [e2] at hqk
      exact hqk.symm
    have := u_nxt h (i := q) (by rw [hqk]; exact hi)
    rw [hqk] at this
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

private lemma sum_u (h : Feasible p v) : ∑ i, v.u i = ((p.n * (p.n + 1) / 2 : ℕ) : ℤ) := by
  have hn := p.hn
  set f : Fin p.n → ℕ := fun i => (v.u i - 1).toNat with hf
  have hge : ∀ i, 1 ≤ v.u i := by
    intro i
    by_cases hi : i = depot p
    · rw [hi, h.hu_depot]
    · have := h.hu_lo i hi; omega
  have hlt : ∀ i, f i < p.n := by
    intro i
    simp only [hf]
    by_cases hi : i = depot p
    · rw [hi, h.hu_depot]; simp; omega
    · have := h.hu_hi i hi; have := h.hu_lo i hi; omega
  have himg : (univ : Finset (Fin p.n)).image f = range p.n := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact hlt i
    · intro ht
      obtain ⟨a, ha⟩ := u_hall h t ht
      exact ⟨a, by simp only [hf, ha]; omega⟩
  have hinj : Set.InjOn f (univ : Finset (Fin p.n)) := by
    refine Finset.card_image_iff.1 ?_
    rw [himg]; simp
  have hu : ∀ i, v.u i = (f i : ℤ) + 1 := by
    intro i; have := hge i; simp only [hf]; omega
  have key : ∀ m : ℕ, 2 * ∑ t ∈ range m, ((t : ℤ) + 1) = (m : ℤ) * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hdiv : (p.n * (p.n + 1) / 2) * 2 = p.n * (p.n + 1) :=
    Nat.div_mul_cancel (even_iff_two_dvd.1 (Nat.even_mul_succ_self p.n))
  have hdiv' : (((p.n * (p.n + 1) / 2 : ℕ) : ℤ)) * 2 = (p.n : ℤ) * (p.n + 1) := by
    exact_mod_cast hdiv
  have hs : ∑ i, v.u i = ∑ t ∈ range p.n, ((t : ℤ) + 1) := by
    calc ∑ i, v.u i = ∑ i, ((f i : ℤ) + 1) := Finset.sum_congr rfl (fun i _ => hu i)
      _ = ∑ t ∈ (univ : Finset (Fin p.n)).image f, ((t : ℤ) + 1) :=
          (Finset.sum_image (g := f) (f := fun t : ℕ => ((t : ℤ) + 1))
            (fun a ha b hb e => hinj ha hb e)).symm
      _ = ∑ t ∈ range p.n, ((t : ℤ) + 1) := by rw [himg]
  have := key p.n
  linarith

end Tour

private lemma mem_nbList (p : Params) (lo : ℕ) (i j : Fin p.n) (hj : j ∈ nbList p lo i) :
    j ≠ i ∧ lo ≤ j.val := by
  unfold nbList at hj
  rw [List.mem_mergeSort] at hj
  simpa using hj

private lemma card_ins {α : Type} [DecidableEq α] (a : α) (s : Finset α) (k : ℕ)
    (h : s.card ≤ k) : (insert a s).card ≤ k + 1 :=
  (Finset.card_insert_le _ _).trans (by omega)

private lemma card_sing {α : Type} (a : α) : ({a} : Finset α).card ≤ 1 := by simp

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  change Feasible p v at h
  intro hn7
  have hne : ∀ (i : Fin p.n) (S : Finset (Fin p.n)), i ∈ S → S.Nonempty := fun i S hi => ⟨i, hi⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j _
    exact two_cyc h i j
  · intro i a _ b _ _
    have := arcSum_le h {i, nbk p i a, nbk p i b} 3 ⟨i, by simp⟩
      (card_ins _ _ 2 (card_ins _ _ 1 (card_sing _))) (by omega)
    omega
  · intro i
    constructor
    · have := arcSum_le h {i, nbk p i 0, nbk p i 1, nbk p i 2} 4 ⟨i, by simp⟩
        (card_ins _ _ 3 (card_ins _ _ 2 (card_ins _ _ 1 (card_sing _)))) (by omega)
      omega
    · have := arcSum_le h {i, nbk p i 0, nbk p i 1, nbk p i 3} 4 ⟨i, by simp⟩
        (card_ins _ _ 3 (card_ins _ _ 2 (card_ins _ _ 1 (card_sing _)))) (by omega)
      omega
  · intro i
    have := arcSum_le h {i, nbk p i 0, nbk p i 1, nbk p i 2, nbk p i 3} 5 ⟨i, by simp⟩
      (card_ins _ _ 4 (card_ins _ _ 3 (card_ins _ _ 2 (card_ins _ _ 1 (card_sing _))))) (by omega)
    omega
  · intro i
    have := arcSum_le h {i, nbk p i 0, nbk p i 1, nbk p i 2, nbk p i 3, nbk p i 4} 6
      ⟨i, by simp⟩
      (card_ins _ _ 5 (card_ins _ _ 4 (card_ins _ _ 3 (card_ins _ _ 2
        (card_ins _ _ 1 (card_sing _)))))) (by omega)
    omega
  · intro hn8 i
    have := arcSum_le h {i, nbk p i 0, nbk p i 1, nbk p i 2, nbk p i 3, nbk p i 4, nbk p i 5} 7
      ⟨i, by simp⟩
      (card_ins _ _ 6 (card_ins _ _ 5 (card_ins _ _ 4 (card_ins _ _ 3 (card_ins _ _ 2
        (card_ins _ _ 1 (card_sing _))))))) (by omega)
    omega
  · intro hn9 i
    have := arcSum_le h
      {i, nbk p i 0, nbk p i 1, nbk p i 2, nbk p i 3, nbk p i 4, nbk p i 5, nbk p i 6} 8
      ⟨i, by simp⟩
      (card_ins _ _ 7 (card_ins _ _ 6 (card_ins _ _ 5 (card_ins _ _ 4 (card_ins _ _ 3
        (card_ins _ _ 2 (card_ins _ _ 1 (card_sing _)))))))) (by omega)
    omega
  · intro i hi j hj
    have hj' := mem_nbList p 1 i j (List.mem_of_mem_take hj)
    have hjd : j ≠ depot p := by
      intro e
      have := hj'.2
      rw [e] at this
      simp [depot] at this
    exact ⟨dl_cut h i j hi hjd, dl_cut h j i hjd hi⟩
  · intro j hj
    exact depot_cuts h j hj
  · exact sum_u h

end EvoCut.Tsp.CutProof
