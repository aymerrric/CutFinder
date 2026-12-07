/- LIBRARY LABELS
name:       tsp_muse-spark-1.3-contributor_harpie_20261122_152711_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_muse-spark-1.3-contributor_harpie_20261122_152711_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Hybrid keeps Parent 1's light backbone as structure: single-commodity Gavish-Graves flow of n-1 units out of depot 1 with unit demand elsewhere usable only where x=1 capped by (n-1)x[1,j] and (n-2)x[i,j] feasible by putting n-k flow on the k-th tour arc and 0 on return, plus O(n) geometry-guided DFJ pair/triple cuts and depot u-links, and injects Parent 2's numerical/conditional features: permutat...
families:   flow formulation; sum of positions; depot position bounds; 2-cycle elimination; lifted MTZ; subtour on node sets
labels:     Gavish-Graves single-commodity flow; permutation sum of MTZ positions (u-sum equality); lifted MTZ bounds linked to depot arcs; 2-cycle elimination (depot pairs and nearest-neighbour pairs); lifted MTZ consecutive-pair constraints (Desrochers-Laporte); subtour elimination (DFJ) on nearest-neighbour node sets
techniques: sum of binaries equal to 1 has exactly one nonzero term, so each city has a unique successor; successor map is injective hence bijective on the finite city set (each city is entered exactly once); MTZ positions increase by exactly 1 along each arc not entering the depot, via a telescoping sum of nonnegative slacks forced to zero; last city before the depot has position n; a set of cities closed under successor contains the depot and therefore all n positions, so it has at least n elements; DFJ: a proper nonempty subset has at least one city whose successor leaves it, so internal arcs number at most card minus 1; explicit flow witness f i j = x i j * (n - u i) satisfies the Gavish-Graves conservation, capacity and linking constraints; positions form a permutation of 1..n, so their sum is n(n+1)/2 by reindexing and a range-sum induction
summary:    The cut bundles a Gavish-Graves flow, a permutation sum on MTZ positions, lifted MTZ bounds linked to depot arcs, 2-cycle and consecutive-pair constraints on depot and nearest-neighbour pairs, and DFJ subtour cuts on the 2 or 3 nearest neighbours of a city. The proof extracts the unique successor function from the binary degree constraints, shows it is a bijection with positions increasing by one along the tour, then derives each constraint by case analysis on the arc variables, a closed-set cardinality argument for DFJ, and an explicit flow x*(n-u) as the witness.
lines:      464 (proof part 418)
prover:     sonnet agent   source: tsp_muse-spark-1.3-contributor_harpie_20261122_152711_sonnet_agent   added: 2026-12-05
lemmas:
  def IsNN (p : Params) (i j : Fin p.n) : Prop
  def InDone (p : Params) (a b : Fin p.n) : Prop
  def IsNear (p : Params) (i : Fin p.n) (k : ℕ) (T : Finset (Fin p.n)) : Prop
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
  lemma dfj' (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
  lemma x_one (h : Feasible p v) {i j : Fin p.n} (hx : v.x i j = 1) : nxt h i = j
  lemma step (h : Feasible p v) (i j : Fin p.n) (hj : j ≠ depot p)
  lemma before_depot (h : Feasible p v) (i : Fin p.n)
  lemma after_depot (h : Feasible p v) (j : Fin p.n) (hj : j ≠ depot p)
  lemma low (h : Feasible p v) (i : Fin p.n) (hi : i ≠ depot p)
  lemma up (h : Feasible p v) (i : Fin p.n)
  lemma flow_ex (h : Feasible p v) : ∃ f : Fin p.n → Fin p.n → ℝ,
  lemma pair_le (h : Feasible p v) {i j : Fin p.n} (hij : i ≠ j)
  lemma pos_surj (h : Feasible p v) : ∀ t : ℕ, t < p.n → ∃ a, v.u a = (t : ℤ) + 1
  lemma sum_range_aux (m : ℕ)
  lemma perm_sum (h : Feasible p v)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- `j` is the nearest city to `i` (other than `i`), ties broken by smallest index, as Python's `min`. -/
def IsNN (p : Params) (i j : Fin p.n) : Prop :=
  j ≠ i ∧ (∀ k : Fin p.n, k ≠ i → p.c i j ≤ p.c i k) ∧
    (∀ k : Fin p.n, k ≠ i → p.c i k = p.c i j → j ≤ k)

/-- `(a, b)` with `a < b` is in Python's `done` set: a depot pair or a nearest-neighbour pair. -/
def InDone (p : Params) (a b : Fin p.n) : Prop :=
  a < b ∧ (a = depot p ∨ ∃ i j : Fin p.n, IsNN p i j ∧ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)))

/-- `T` is the set of the first `k` cities after sorting the others by cost from `i` (stable). -/
def IsNear (p : Params) (i : Fin p.n) (k : ℕ) (T : Finset (Fin p.n)) : Prop :=
  T.card = k ∧ (∀ j ∈ T, j ≠ i) ∧
    (∀ j ∈ T, ∀ l : Fin p.n, l ≠ i → l ∉ T → (p.c i j < p.c i l ∨ (p.c i j = p.c i l ∧ j < l)))

/-- The cut: Gavish-Graves flow with auxiliary `f`, permutation sum, u-links, pair, consecutive and DFJ cuts. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∃ f : Fin p.n → Fin p.n → ℝ,
    (∀ i j : Fin p.n, j ≠ depot p → i ≠ j → 0 ≤ f i j ∧ f i j ≤ (p.n : ℝ) - 1) ∧
    (∑ j ∈ Finset.univ.filter (fun j : Fin p.n => j ≠ depot p), f (depot p) j = (p.n : ℝ) - 1) ∧
    (∀ i : Fin p.n, i ≠ depot p →
      (∑ j ∈ Finset.univ.filter (fun j : Fin p.n => j ≠ i), f j i)
        - (∑ j ∈ Finset.univ.filter (fun j : Fin p.n => j ≠ depot p ∧ j ≠ i), f i j) = 1) ∧
    (∀ j : Fin p.n, j ≠ depot p → f (depot p) j ≤ ((p.n : ℝ) - 1) * (v.x (depot p) j : ℝ)) ∧
    (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i ≠ j →
      f i j ≤ ((p.n : ℝ) - 2) * (v.x i j : ℝ)) ∧
    (∑ i : Fin p.n, v.u i = (((p.n * (p.n + 1)) / 2 : ℕ) : ℤ)) ∧
    (∀ i : Fin p.n, i ≠ depot p → v.u i + v.x (depot p) i ≥ 3) ∧
    (∀ i : Fin p.n, i ≠ depot p → v.u i + ((p.n : ℤ) - 2) * v.x (depot p) i ≤ (p.n : ℤ)) ∧
    (∀ i : Fin p.n, i ≠ depot p → v.u i - ((p.n : ℤ) - 2) * v.x i (depot p) ≥ 2) ∧
    (∀ i : Fin p.n, i ≠ depot p → v.x (depot p) i + v.x i (depot p) ≤ 1) ∧
    (∀ a b : Fin p.n, InDone p a b → v.x a b + v.x b a ≤ 1) ∧
    (∀ a b : Fin p.n, InDone p a b → a ≠ depot p → b ≠ depot p →
      (v.u b - v.u a + ((p.n : ℤ) - 3) * v.x a b + ((p.n : ℤ) - 1) * v.x b a ≤ (p.n : ℤ) - 2) ∧
      (v.u a - v.u b + ((p.n : ℤ) - 3) * v.x b a + ((p.n : ℤ) - 1) * v.x a b ≤ (p.n : ℤ) - 2)) ∧
    (∀ i : Fin p.n, ∀ k : ℕ, (k = 2 ∨ k = 3) → ∀ T : Finset (Fin p.n), IsNear p i k T →
      (insert i T).card < p.n →
      (∑ a ∈ insert i T, ∑ b ∈ insert i T, (if a ≠ b then v.x a b else 0))
        ≤ ((insert i T).card : ℤ) - 1)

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

private lemma dfj' (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
    (hlt : S.card < p.n) :
    ∑ a ∈ S, ∑ b ∈ S, v.x a b ≤ (S.card : ℤ) - 1 := by
  have := dfj h S hne hlt
  rwa [Finset.sum_congr rfl (fun a _ =>
    Finset.sum_erase S (f := fun b => v.x a b) (h.hx_self a))] at this

private lemma x_one (h : Feasible p v) {i j : Fin p.n} (hx : v.x i j = 1) : nxt h i = j := by
  by_contra hne
  have := x_eq h i j
  rw [if_neg (fun e => hne e.symm)] at this
  omega

private lemma step (h : Feasible p v) (i j : Fin p.n) (hj : j ≠ depot p) :
    v.x i j = 0 ∨ v.u j = v.u i + 1 := by
  rcases h.hx_bin i j with a | a
  · exact Or.inl a
  · right
    have e := x_one h a
    have hj' : nxt h i ≠ depot p := by rw [e]; exact hj
    have := u_nxt h hj'
    rwa [e] at this

private lemma before_depot (h : Feasible p v) (i : Fin p.n) :
    v.x i (depot p) = 0 ∨ v.u i = p.n := by
  rcases h.hx_bin i (depot p) with a | a
  · exact Or.inl a
  · exact Or.inr (u_last h (x_one h a))

private lemma after_depot (h : Feasible p v) (j : Fin p.n) (hj : j ≠ depot p) :
    v.x (depot p) j = 0 ∨ v.u j = 2 := by
  rcases step h (depot p) j hj with a | a
  · exact Or.inl a
  · right; rw [a, h.hu_depot]; norm_num

private lemma low (h : Feasible p v) (i : Fin p.n) (hi : i ≠ depot p) :
    v.x (depot p) i = 1 ∨ 3 ≤ v.u i := by
  obtain ⟨k, hk⟩ := (nxt_bij h).2 i
  by_cases hkd : k = depot p
  · subst hkd; left; rw [← hk]; exact x_nxt h _
  · right
    have hi' : nxt h k ≠ depot p := by rw [hk]; exact hi
    have h1 := u_nxt h hi'
    rw [hk] at h1
    have := h.hu_lo k hkd
    omega

private lemma up (h : Feasible p v) (i : Fin p.n) :
    v.x i (depot p) = 1 ∨ v.u i ≤ (p.n : ℤ) - 1 := by
  by_cases hl : nxt h i = depot p
  · left; rw [← hl]; exact x_nxt h i
  · right
    have h1 := u_nxt h hl
    have := h.hu_hi _ hl
    omega

private lemma flow_ex (h : Feasible p v) : ∃ f : Fin p.n → Fin p.n → ℝ,
    (∀ i j : Fin p.n, i ≠ j → j ≠ depot p → 0 ≤ f i j ∧ f i j ≤ (p.n : ℝ) - 1) ∧
    (∑ j ∈ (Finset.univ : Finset (Fin p.n)).filter (fun j => j ≠ depot p), f (depot p) j
        = (p.n : ℝ) - 1) ∧
    (∀ k : Fin p.n, k ≠ depot p →
      (∑ i ∈ (Finset.univ : Finset (Fin p.n)).filter (fun i => i ≠ k), f i k)
        - (∑ j ∈ (Finset.univ : Finset (Fin p.n)).filter (fun j => j ≠ depot p ∧ j ≠ k), f k j)
        = 1) ∧
    (∀ j : Fin p.n, j ≠ depot p → f (depot p) j = ((p.n : ℝ) - 1) * (v.x (depot p) j : ℝ)) ∧
    (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i ≠ j →
      f i j ≤ ((p.n : ℝ) - 2) * (v.x i j : ℝ)) := by
  have hlo : ∀ i, i ≠ depot p → (2 : ℝ) ≤ v.u i := fun i hi => by exact_mod_cast h.hu_lo i hi
  have hhi : ∀ i, i ≠ depot p → (v.u i : ℝ) ≤ p.n := fun i hi => by exact_mod_cast h.hu_hi i hi
  have hud : (v.u (depot p) : ℝ) = 1 := by exact_mod_cast h.hu_depot
  have hn4 : (4 : ℝ) ≤ p.n := by exact_mod_cast p.hn
  refine ⟨fun i j => (v.x i j : ℝ) * ((p.n : ℝ) - v.u i), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij hj
    dsimp only
    rcases h.hx_bin i j with a | a <;> simp only [a, Int.cast_zero, Int.cast_one]
    · constructor <;> linarith
    · by_cases hi : i = depot p
      · subst hi; rw [hud]; constructor <;> linarith
      · have := hlo i hi; have := hhi i hi; constructor <;> linarith
  · dsimp only
    rw [hud, ← Finset.sum_mul]
    have h1 : ∑ j ∈ (Finset.univ : Finset (Fin p.n)).filter (fun j => j ≠ depot p),
        (v.x (depot p) j : ℝ) = ∑ j, (v.x (depot p) j : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with hj
      · rfl
      · have : j = depot p := not_not.1 hj
        subst this; simp [h.hx_self]
    have h2 : ∑ j, (v.x (depot p) j : ℝ) = 1 := by
      have := congrArg (Int.cast : ℤ → ℝ) (h.hout (depot p))
      push_cast at this; exact this
    rw [h1, h2]; ring
  · intro k hk
    dsimp only
    obtain ⟨pi, hpi⟩ := (nxt_bij h).2 k
    have hpk : pi ≠ k := fun e => nxt_ne h k (by rw [e] at hpi; exact hpi)
    have hin : ∑ i ∈ (Finset.univ : Finset (Fin p.n)).filter (fun i => i ≠ k),
        (v.x i k : ℝ) * ((p.n : ℝ) - v.u i) = (p.n : ℝ) - v.u pi := by
      have e : ∀ i, (v.x i k : ℝ) * ((p.n : ℝ) - v.u i)
          = if i = pi then ((p.n : ℝ) - v.u pi) else 0 := by
        intro i
        by_cases hi : i = pi
        · rw [if_pos hi, hi]
          have : v.x pi k = 1 := by rw [← hpi]; exact x_nxt h pi
          rw [this]; simp
        · rw [if_neg hi]
          have := x_eq h i k
          rw [if_neg (fun e => hi (nxt_inj h (e.symm.trans hpi.symm)))] at this
          rw [this]; simp
      rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_ite_eq']
      rw [if_pos (by simp [hpk])]
    have hout : ∑ j ∈ (Finset.univ : Finset (Fin p.n)).filter (fun j => j ≠ depot p ∧ j ≠ k),
        (v.x k j : ℝ) * ((p.n : ℝ) - v.u k) = (p.n : ℝ) - v.u k := by
      have e : ∀ j, (v.x k j : ℝ) * ((p.n : ℝ) - v.u k)
          = if j = nxt h k then ((p.n : ℝ) - v.u k) else 0 := by
        intro j
        rw [x_eq h k j]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · have hnd : nxt h k = depot p := by
          by_contra hne
          exact hm (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, nxt_ne h k⟩)
        have := u_last h hnd
        have : (v.u k : ℝ) = p.n := by exact_mod_cast this
        linarith
    rw [hin, hout]
    have hpd : nxt h pi ≠ depot p := by rw [hpi]; exact hk
    have := u_nxt h hpd
    rw [hpi] at this
    have : (v.u k : ℝ) = v.u pi + 1 := by exact_mod_cast this
    linarith
  · intro j hj
    dsimp only
    rw [hud]; ring
  · intro i j hi hj hij
    dsimp only
    have := hlo i hi
    rcases h.hx_bin i j with a | a <;> simp only [a, Int.cast_zero, Int.cast_one] <;> linarith

private lemma pair_le (h : Feasible p v) {i j : Fin p.n} (hij : i ≠ j) :
    v.x i j + v.x j i ≤ 1 := by
  have := dfj' h {i, j} ⟨i, by simp⟩ (by rw [Finset.card_pair hij]; have := p.hn; omega)
  simp only [Finset.sum_pair hij, h.hx_self, Finset.card_pair hij] at this
  push_cast at this
  omega

private lemma pos_surj (h : Feasible p v) : ∀ t : ℕ, t < p.n → ∃ a, v.u a = (t : ℤ) + 1 := by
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

private lemma sum_range_aux (m : ℕ) :
    (∑ t ∈ Finset.range m, ((t : ℤ) + 1)) * 2 = (m : ℤ) * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring

private lemma perm_sum (h : Feasible p v) :
    ∑ i : Fin p.n, v.u i = (((p.n * (p.n + 1)) / 2 : ℕ) : ℤ) := by
  have hge : ∀ a, 1 ≤ v.u a := by
    intro a
    by_cases ha : a = depot p
    · rw [ha, h.hu_depot]
    · have := h.hu_lo a ha; omega
  have hle : ∀ a, v.u a ≤ p.n := by
    intro a
    by_cases ha : a = depot p
    · rw [ha, h.hu_depot]; have := p.hn; omega
    · exact h.hu_hi a ha
  set g : Fin p.n → ℕ := fun a => (v.u a - 1).toNat with hg
  have hug : ∀ a, v.u a = (g a : ℤ) + 1 := by
    intro a; have := hge a; simp only [hg]; omega
  have himg : (Finset.univ.image g) = Finset.range p.n := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 ht
      have := hle a; have := hug a
      rw [Finset.mem_range]; omega
    · rw [Finset.card_range]
      calc p.n = (Finset.range p.n).card := (Finset.card_range _).symm
        _ ≤ (Finset.univ.image g).card := by
          apply Finset.card_le_card
          intro t ht
          rw [Finset.mem_range] at ht
          obtain ⟨a, ha⟩ := pos_surj h t ht
          refine Finset.mem_image.2 ⟨a, Finset.mem_univ _, ?_⟩
          have := hug a; omega
  have hinj : Set.InjOn g (Finset.univ : Finset (Fin p.n)) := by
    apply Finset.card_image_iff.1
    rw [himg, Finset.card_range, Finset.card_univ, Fintype.card_fin]
  have h1 : ∑ i : Fin p.n, v.u i = ∑ i : Fin p.n, (((g i : ℕ) : ℤ) + 1) :=
    Finset.sum_congr rfl (fun a _ => hug a)
  have h2 : ∑ i : Fin p.n, (((g i : ℕ) : ℤ) + 1) = ∑ t ∈ Finset.range p.n, ((t : ℤ) + 1) := by
    rw [← himg, Finset.sum_image hinj]
  have h3 := sum_range_aux p.n
  have hev : 2 * (p.n * (p.n + 1) / 2) = p.n * (p.n + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self p.n).two_dvd
  have h4 : (2 : ℤ) * (((p.n * (p.n + 1) / 2 : ℕ)) : ℤ) = (p.n : ℤ) * ((p.n : ℤ) + 1) := by
    exact_mod_cast hev
  rw [h1, h2]
  linarith

end Tour

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have h : Feasible p v := h
  have hn := p.hn
  have hdu := h.hu_depot
  obtain ⟨f, f1, f3, f4, f5, f6⟩ := flow_ex h
  refine ⟨f, fun i j hj hij => f1 i j hij hj, f3, f4, fun j hj => (f5 j hj).le, f6,
    perm_sum h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := low h i hi
    have := h.hu_lo i hi
    rcases h.hx_bin (depot p) i with a | a <;> rw [a] <;> omega
  · intro i hi
    have := after_depot h i hi
    have := h.hu_hi i hi
    rcases h.hx_bin (depot p) i with a | a <;> rw [a] <;> omega
  · intro i hi
    have := before_depot h i
    have := h.hu_lo i hi
    rcases h.hx_bin i (depot p) with a | a <;> rw [a] <;> omega
  · intro i hi
    exact pair_le h (Ne.symm hi)
  · intro a b hab
    exact pair_le h (ne_of_lt hab.1)
  · intro a b _ ha hb
    have s1 := step h a b hb
    have s2 := step h b a ha
    have := h.hu_lo a ha
    have := h.hu_lo b hb
    have := h.hu_hi a ha
    have := h.hu_hi b hb
    constructor <;>
    rcases h.hx_bin a b with c | c <;> rcases h.hx_bin b a with d | d <;> rw [c, d] <;> omega
  · intro i k _ T _ hlt
    have hne : (insert i T).Nonempty := ⟨i, by simp⟩
    have := dfj' h (insert i T) hne hlt
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    by_cases hab : a = b
    · subst hab; simp [h.hx_self]
    · simp [hab]

end EvoCut.Tsp.CutProof
