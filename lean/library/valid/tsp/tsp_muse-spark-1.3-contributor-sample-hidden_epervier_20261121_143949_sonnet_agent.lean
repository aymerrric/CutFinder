/- LIBRARY LABELS
name:       tsp_muse-spark-1.3-contributor-sample-hidden_epervier_20261121_143949_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_muse-spark-1.3-contributor-sample-hidden_epervier_20261121_143949_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Lifted MTZ plus cheap-subtour DFJ plus depot linking plus a 1-tree objective bound. Desrochers-Laporte u_i-u_j+n x_ij+(n-2)x_ji<=n-1 implies x_ij+x_ji<=1 and dominates MTZ, depot inequalities u_i+(n-2)x_1i<=n and u_i-(n-2)x_i1>=2 hold with equality when the depot arc is used, DFJ sum_S<=|S|-1 holds for every proper S, and min_1-tree with w=min directed costs is <= any tour, so all are valid; appli...
families:   2-cycle elimination; depot position bounds; lifted MTZ; subtour on node sets; objective lower bound
labels:     depot 2-cycle elimination x[0,i] + x[i,0] <= 1; MTZ position bounds at depot arcs (lifted); lifted MTZ precedence on nearest-neighbour pairs; subtour elimination (DFJ) on neighbourhood node sets; 2-cycle elimination on small node sets; 1-tree (MST plus two depot edges) objective lower bound
techniques: sum of binaries equal to 1 has one nonzero term, so each city has a unique successor; successor map is injective hence bijective (a permutation); MTZ positions increase by exactly 1 along the tour (telescoping sum of nonnegative slacks equals zero); the city preceding the depot has position n; a successor-closed set contains all n cities by position counting; proper nonempty subset cannot be closed, so arcs inside S number at most |S|-1; no 2-cycles since {i, nxt i} would be closed with size 2 < n; Abel summation over the sorted edge list shows Kruskal weight is at most the tour path weight, giving the 1-tree bound
summary:    The cut bundles depot 2-cycle and lifted MTZ bounds, neighbourhood-based MTZ strengthening, DFJ subtour constraints on sets of the k nearest out-neighbours, and a 1-tree lower bound on the objective, all valid for every feasible tour. The proof derives a successor permutation from the assignment constraints, shows MTZ positions step by exactly 1 along the tour, deduces that closed sets have size at least n (so no short subtours or 2-cycles), and for the objective compares Kruskal's MST to the tour's path via Abel summation.
lines:      909 (proof part 829)
prover:     sonnet agent   source: tsp_muse-spark-1.3-contributor-sample-hidden_epervier_20261121_143949_sonnet_agent   added: 2026-11-30
lemmas:
  def edgeLe (p : Params) (a b : ℝ × Fin p.n × Fin p.n) : Prop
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
  lemma prv_ne (h : Feasible p v) (i : Fin p.n) : prv h i ≠ i
  lemma nxt_ne_prv (h : Feasible p v) (i : Fin p.n) : nxt h i ≠ prv h i
  lemma obj_eq (h : Feasible p v) : obj p v = ∑ i, p.c i (nxt h i)
  abbrev Edge (p : Params) := ℝ × Fin p.n × Fin p.n
  abbrev St (p : Params) := (Fin p.n → Fin p.n) × ℝ × ℕ
  lemma fold_proj (R : List (Edge p)) : ∀ s : St p,
  lemma step_acc (s : St p) (e : Edge p) : ∃ a : ℕ, (a = 0 ∨ a = 1) ∧
  lemma abel (isP : Edge p → Bool) (Good : St p → List (Edge p) → Prop)
  def offD (p : Params) : Finset (Fin p.n) := univ.filter (fun j => j ≠ depot p)
  lemma ne_depot {i : Fin p.n} : i ≠ depot p ↔ 1 ≤ i.val
  lemma mem_offD {i : Fin p.n} : i ∈ offD p ↔ i ≠ depot p := by simp [offD]
  lemma merge_card (lab : Fin p.n → Fin p.n) (a b : Fin p.n) (ha : a ∈ offD p)
  lemma ed_cases (h : Feasible p v) (i : Fin p.n)
  lemma ed_fst (h : Feasible p v) (i : Fin p.n) : (ed h i).1 = sw p i (nxt h i)
  lemma ed_inj (h : Feasible p v) {i j : Fin p.n} (e : ed h i = ed h j) : i = j
  lemma isPe_ed (h : Feasible p v) (i : Fin p.n) : isPe h (ed h i) = true
  lemma cross (h : Feasible p v) (lab : Fin p.n → Fin p.n) : ∀ V : Finset (Fin p.n),
  lemma mem_edgeList (e : Edge p) : e ∈ edgeList p ↔
  lemma edgeList_nodup : (edgeList p).Nodup
  lemma sw_nn (a b : Fin p.n) : 0 ≤ sw p a b := le_min (p.hc_nn a b) (p.hc_nn b a)
  lemma sorted_sort (l : List (Edge p))
  lemma mst_le (h : Feasible p v)
  lemma two_le (l r : List ℝ) (x y : ℝ) (hp : l.Perm (x :: y :: r))
  lemma others_perm (i s q : Fin p.n) (hs : s ≠ i) (hq : q ≠ i) (hsq : s ≠ q)
  lemma tree_le (h : Feasible p v) : oneTreeLB p ≤ obj p v
  lemma outRank_lt (i j k : Fin p.n) (hj : j ≠ i) (hk : k ≠ i)
  lemma outRank_inj (i j k : Fin p.n) (hj : j ≠ i) (hk : k ≠ i)
  lemma nearSet_card (i : Fin p.n) (k : ℕ) : (nearSet p i k).card ≤ k + 1
  lemma dl2 {p : Params} {v : Vars p} (h : Feasible p v) {a b : Fin p.n}
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

open Classical in
/-- Rank of j among the cities other than the depot and i, by pair cost c i j + c j i, ties broken by index (the sort of `cand`). -/
noncomputable def nearRank (p : Params) (i j : Fin p.n) : ℕ :=
  (Finset.univ.filter fun j' : Fin p.n => j' ≠ depot p ∧ j' ≠ i ∧
    (p.c i j' + p.c j' i < p.c i j + p.c j i ∨
      (p.c i j' + p.c j' i = p.c i j + p.c j i ∧ j' < j))).card

/-- j belongs to the K = 5 cheapest partners `cand[:K]` of city i (both non-depot). -/
noncomputable def inK (p : Params) (i j : Fin p.n) : Prop :=
  i ≠ depot p ∧ j ≠ depot p ∧ j ≠ i ∧ nearRank p i j < 5

open Classical in
/-- Rank of j among the out-neighbours of i, sorted by (c i j, j). -/
noncomputable def outRank (p : Params) (i j : Fin p.n) : ℕ :=
  (Finset.univ.filter fun j' : Fin p.n => j' ≠ i ∧
    (p.c i j' < p.c i j ∨ (p.c i j' = p.c i j ∧ j' < j))).card

open Classical in
/-- The set made of i and its k cheapest out-neighbours. -/
noncomputable def nearSet (p : Params) (i : Fin p.n) (k : ℕ) : Finset (Fin p.n) :=
  insert i (Finset.univ.filter fun j : Fin p.n => j ≠ i ∧ outRank p i j < k)

/-- Lexicographic order on (weight, i, j) edges, as in Python's tuple sort. -/
def edgeLe (p : Params) (a b : ℝ × Fin p.n × Fin p.n) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)))

open Classical in
/-- Sorted edge list (w, i, j), i < j both non-depot, w = min of the two directed costs. -/
noncomputable def edgeList (p : Params) : List (ℝ × Fin p.n × Fin p.n) :=
  (((List.finRange p.n).flatMap fun i =>
    (List.finRange p.n).filterMap fun j =>
      if i ≠ depot p ∧ j ≠ depot p ∧ i < j then some (min (p.c i j) (p.c j i), i, j) else none)
    ).mergeSort (fun a b => decide (edgeLe p a b))

open Classical in
/-- One Kruskal step: state is (component label, cost); merges components when the edge joins two. -/
noncomputable def kruskalStep (p : Params) (s : (Fin p.n → Fin p.n) × ℝ)
    (e : ℝ × Fin p.n × Fin p.n) : (Fin p.n → Fin p.n) × ℝ :=
  if s.1 e.2.1 ≠ s.1 e.2.2 then
    (fun k => if s.1 k = s.1 e.2.1 then s.1 e.2.2 else s.1 k, s.2 + e.1)
  else s

/-- Cost of the minimum spanning tree on the non-depot cities (Kruskal). -/
noncomputable def mstCost (p : Params) : ℝ :=
  ((edgeList p).foldl (kruskalStep p) (fun k => k, 0)).2

open Classical in
/-- Sorted weights min(c 1 j, c j 1) of the depot-incident edges, j non-depot. -/
noncomputable def incidentSorted (p : Params) : List ℝ :=
  (((List.finRange p.n).filter fun j => decide (j ≠ depot p)).map
    fun j => min (p.c (depot p) j) (p.c j (depot p))).mergeSort (fun a b => decide (a ≤ b))

/-- The 1-tree lower bound LB of the Python code. -/
noncomputable def oneTreeLB (p : Params) : ℝ :=
  mstCost p + (incidentSorted p).getD 0 0 + (incidentSorted p).getD 1 0

/-- The cut: exactly the constraints added by the Python code. -/
noncomputable def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i : Fin p.n, i ≠ depot p → v.x (depot p) i + v.x i (depot p) ≤ 1) ∧
  (∀ i : Fin p.n, i ≠ depot p →
    v.u i + ((p.n : ℤ) - 2) * v.x (depot p) i ≤ (p.n : ℤ)) ∧
  (∀ i : Fin p.n, i ≠ depot p →
    v.u i - ((p.n : ℤ) - 2) * v.x i (depot p) ≥ 2) ∧
  (∀ a b : Fin p.n, a < b → (inK p a b ∨ inK p b a) →
    (v.u a - v.u b + (p.n : ℤ) * v.x a b + ((p.n : ℤ) - 2) * v.x b a ≤ (p.n : ℤ) - 1) ∧
    (v.u b - v.u a + (p.n : ℤ) * v.x b a + ((p.n : ℤ) - 2) * v.x a b ≤ (p.n : ℤ) - 1)) ∧
  (∀ i : Fin p.n,
    ∑ a ∈ nearSet p i 2, ∑ b ∈ (nearSet p i 2).erase a, v.x a b ≤ 2) ∧
  (7 + 1 < p.n → ∀ i : Fin p.n,
    ∑ a ∈ nearSet p i 7, ∑ b ∈ (nearSet p i 7).erase a, v.x a b
      ≤ ((nearSet p i 7).card : ℤ) - 1) ∧
  (obj p v ≥ oneTreeLB p - 1e-6)

/-! ### Tour structure: successor, exact positions, no short subtour -/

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
    ∑ b ∈ S.filter (fun b => b ≠ a), v.x a b = if nxt h a ∈ S then 1 else 0 := by
  simp_rw [x_eq h a]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_filter, nxt_ne h a]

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

private noncomputable def prv (h : Feasible p v) (i : Fin p.n) : Fin p.n :=
  Function.surjInv (nxt_bij h).2 i

private lemma nxt_prv (h : Feasible p v) (i : Fin p.n) : nxt h (prv h i) = i :=
  Function.surjInv_eq (nxt_bij h).2 i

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

private lemma obj_eq (h : Feasible p v) : obj p v = ∑ i, p.c i (nxt h i) := by
  unfold obj
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : ∀ j, (v.x i j : ℝ) = if j = nxt h i then 1 else 0 := fun j => by
    rw [x_eq h i j]; split_ifs <;> simp
  simp_rw [this, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

end Tour

/-! ### Kruskal: its weight is at most that of the tour's path on the off-depot cities -/

section Kruskal

variable {p : Params}

private abbrev Edge (p : Params) := ℝ × Fin p.n × Fin p.n
private abbrev St (p : Params) := (Fin p.n → Fin p.n) × ℝ × ℕ

/-- Symmetric weight `min (c a b) (c b a)`. -/
private noncomputable def sw (p : Params) (a b : Fin p.n) : ℝ := min (p.c a b) (p.c b a)

/-- Kruskal step with an edge counter, no cap. -/
private noncomputable def kstep (p : Params) (s : St p) (e : Edge p) : St p :=
  if s.1 e.2.1 ≠ s.1 e.2.2 then
    (fun w => if s.1 w = s.1 e.2.1 then s.1 e.2.2 else s.1 w, s.2.1 + e.1, s.2.2 + 1)
  else s

private lemma fold_proj (R : List (Edge p)) : ∀ s : St p,
    R.foldl (kruskalStep p) (s.1, s.2.1) =
      ((R.foldl (kstep p) s).1, (R.foldl (kstep p) s).2.1) := by
  induction R with
  | nil => intro s; rfl
  | cons e R ih =>
    intro s
    simp only [List.foldl_cons]
    have : kruskalStep p (s.1, s.2.1) e =
        ((kstep p s e).1, (kstep p s e).2.1) := by
      unfold kruskalStep kstep
      by_cases hc : s.1 e.2.1 = s.1 e.2.2 <;> simp [hc]
    rw [this]
    exact ih (kstep p s e)

private lemma step_acc (s : St p) (e : Edge p) : ∃ a : ℕ, (a = 0 ∨ a = 1) ∧
    (kstep p s e).2.1 = s.2.1 + a * e.1 ∧ (kstep p s e).2.2 = s.2.2 + a := by
  unfold kstep
  split_ifs
  · exact ⟨1, Or.inr rfl, by simp, rfl⟩
  · exact ⟨0, Or.inl rfl, by simp, rfl⟩

/-- Abel summation along the sorted edge list. -/
private lemma abel (isP : Edge p → Bool) (Good : St p → List (Edge p) → Prop)
    (hpres : ∀ s e R, Good s (e :: R) → Good (kstep p s e) R)
    (hbound : ∀ s R, Good s R → (s.2.2 : ℝ) ≤ (p.n : ℝ) - 2 ∧
      (p.n : ℝ) - 2 - s.2.2 ≤ ((R.filter isP).length : ℝ)) :
    ∀ (R : List (Edge p)) (s : St p) (θ : ℝ), R.Pairwise (fun e g => e.1 ≤ g.1) →
      (∀ e ∈ R, θ ≤ e.1) → Good s R →
      (R.foldl (kstep p) s).2.1 - s.2.1 ≤ ((R.filter isP).map (·.1)).sum
        - (((R.filter isP).length : ℝ) - ((p.n : ℝ) - 2 - s.2.2)) * θ := by
  intro R
  induction R with
  | nil =>
    intro s θ _ _ hG
    have := hbound s [] hG
    simp only [List.filter_nil, List.length_nil, CharP.cast_eq_zero] at this
    have h0 : (p.n : ℝ) - 2 - s.2.2 = 0 := by linarith
    simp [h0]
  | cons e R ih =>
    intro s θ hsort hθ hG
    obtain ⟨a, ha, hacc, hcnt⟩ := step_acc s e
    have ih' := ih (kstep p s e) e.1 (List.pairwise_cons.1 hsort).2
      (fun g hg => (List.pairwise_cons.1 hsort).1 g hg) (hpres s e R hG)
    have hb := (hbound s (e :: R) hG).2
    have hw : θ ≤ e.1 := hθ e List.mem_cons_self
    rw [hacc, hcnt] at ih'
    rw [List.foldl_cons]
    cases hP : isP e
    · simp only [List.filter_cons, hP, Bool.false_eq_true, if_false] at hb ⊢
      have hpr := mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hw)
      rcases ha with rfl | rfl <;> push_cast at ih' ⊢ <;> nlinarith
    · simp only [List.filter_cons, hP, if_true, List.map_cons, List.sum_cons,
        List.length_cons] at hb ⊢
      push_cast at hb ⊢
      have hpr := mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hw)
      rcases ha with rfl | rfl <;> push_cast at ih' ⊢ <;> nlinarith

private def offD (p : Params) : Finset (Fin p.n) := univ.filter (fun j => j ≠ depot p)

private lemma ne_depot {i : Fin p.n} : i ≠ depot p ↔ 1 ≤ i.val := by
  constructor
  · intro hi; by_contra hc; apply hi; ext; simp [depot]; omega
  · intro hi e; rw [e] at hi; simp [depot] at hi

private lemma mem_offD {i : Fin p.n} : i ∈ offD p ↔ i ≠ depot p := by simp [offD]

private lemma merge_card (lab : Fin p.n → Fin p.n) (a b : Fin p.n) (ha : a ∈ offD p)
    (hb : b ∈ offD p) (hab : lab a ≠ lab b) :
    ((offD p).image (fun w => if lab w = lab a then lab b else lab w)).card + 1 =
      ((offD p).image lab).card := by
  have : (offD p).image (fun w => if lab w = lab a then lab b else lab w) =
      ((offD p).image lab).erase (lab a) := by
    ext y
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨w, hw, rfl⟩
      split_ifs with hwa
      · exact ⟨Ne.symm hab, b, hb, rfl⟩
      · exact ⟨hwa, w, hw, rfl⟩
    · rintro ⟨hy, w, hw, rfl⟩
      exact ⟨w, hw, by rw [if_neg hy]⟩
  rw [this, Finset.card_erase_add_one (mem_image_of_mem lab ha)]

variable {v : Vars p}

private noncomputable def ed (h : Feasible p v) (i : Fin p.n) : Edge p :=
  if i < nxt h i then (sw p i (nxt h i), i, nxt h i) else (sw p (nxt h i) i, nxt h i, i)

private lemma ed_cases (h : Feasible p v) (i : Fin p.n) :
    ((ed h i).2.1 = i ∧ (ed h i).2.2 = nxt h i) ∨ ((ed h i).2.1 = nxt h i ∧ (ed h i).2.2 = i) := by
  unfold ed; split_ifs <;> simp

private lemma ed_fst (h : Feasible p v) (i : Fin p.n) : (ed h i).1 = sw p i (nxt h i) := by
  unfold ed; split_ifs
  · rfl
  · exact min_comm _ _

private lemma ed_inj (h : Feasible p v) {i j : Fin p.n} (e : ed h i = ed h j) : i = j := by
  have e1 : (ed h i).2.1 = (ed h j).2.1 := by rw [e]
  have e2 : (ed h i).2.2 = (ed h j).2.2 := by rw [e]
  rcases ed_cases h i with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases ed_cases h j with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · rw [a1, b1] at e1; exact e1
  · rw [a1, b1] at e1; rw [a2, b2] at e2
    exfalso; exact no2 h j (by rw [← e1, e2])
  · rw [a1, b1] at e1; rw [a2, b2] at e2
    exfalso; exact no2 h i (by rw [e1, ← e2])
  · rw [a2, b2] at e2; exact e2

private noncomputable def isPe (h : Feasible p v) (e : Edge p) : Bool :=
  decide (nxt h e.2.1 = e.2.2 ∨ nxt h e.2.2 = e.2.1)

private lemma isPe_ed (h : Feasible p v) (i : Fin p.n) : isPe h (ed h i) = true := by
  unfold isPe
  rcases ed_cases h i with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [a1, a2] <;> simp

private noncomputable def Pn (h : Feasible p v) : Finset (Fin p.n) :=
  (offD p).filter (fun i => nxt h i ≠ depot p)

/-- Along the path, the number of labels is at most one plus the number of label changes. -/
private lemma cross (h : Feasible p v) (lab : Fin p.n → Fin p.n) : ∀ V : Finset (Fin p.n),
    V ⊆ offD p → V.Nonempty → (∀ a ∈ V, nxt h a ≠ depot p → nxt h a ∈ V) →
    (V.image lab).card ≤
      1 + (V.filter (fun i => nxt h i ≠ depot p ∧ lab i ≠ lab (nxt h i))).card := by
  intro V
  induction V using Finset.strongInduction with
  | H V ih =>
    intro hsub hne hcl
    obtain ⟨i, hiV, himin⟩ := Finset.exists_min_image V v.u hne
    by_cases hV' : (V.erase i).Nonempty
    · have hid : i ≠ depot p := mem_offD.1 (hsub hiV)
      have hni : nxt h i ≠ depot p := by
        intro e
        have hui := u_last h e
        obtain ⟨j, hj⟩ := hV'
        have hjV := Finset.mem_of_mem_erase hj
        have hji := Finset.ne_of_mem_erase hj
        have hjd : j ≠ depot p := mem_offD.1 (hsub hjV)
        have huj := himin j hjV
        have hhj := h.hu_hi j hjd
        by_cases hnj : nxt h j = depot p
        · exact hji (nxt_inj h (hnj.trans e.symm))
        · have := u_nxt h hnj
          have := h.hu_hi _ hnj
          omega
      have hnV' : nxt h i ∈ V.erase i := Finset.mem_erase.2 ⟨nxt_ne h i, hcl i hiV hni⟩
      have hcl' : ∀ a ∈ V.erase i, nxt h a ≠ depot p → nxt h a ∈ V.erase i := by
        intro a ha hna
        refine Finset.mem_erase.2 ⟨?_, hcl a (Finset.mem_of_mem_erase ha) hna⟩
        intro e
        have h1 := u_nxt h hna
        have h2 := himin a (Finset.mem_of_mem_erase ha)
        rw [e] at h1
        omega
      have hIH := ih (V.erase i) (Finset.erase_ssubset hiV)
        ((Finset.erase_subset _ _).trans hsub) hV' hcl'
      have hins : V = insert i (V.erase i) := (Finset.insert_erase hiV).symm
      have hnot : i ∉ V.erase i := Finset.notMem_erase i V
      rw [hins, Finset.image_insert, Finset.filter_insert]
      by_cases hlab : lab i = lab (nxt h i)
      · have hmem : lab i ∈ (V.erase i).image lab := by
          rw [hlab]; exact mem_image_of_mem lab hnV'
        rw [Finset.insert_eq_of_mem hmem, if_neg (by tauto)]
        exact hIH
      · rw [if_pos ⟨hni, hlab⟩,
          Finset.card_insert_of_notMem (fun hh => hnot (Finset.mem_filter.1 hh).1)]
        have := Finset.card_insert_le (lab i) ((V.erase i).image lab)
        omega
    · have : V = {i} := by
        rw [Finset.not_nonempty_iff_eq_empty] at hV'
        rw [← Finset.insert_erase hiV, hV']; rfl
      rw [this, Finset.image_singleton, Finset.card_singleton]
      omega

private lemma mem_edgeList (e : Edge p) : e ∈ edgeList p ↔
    1 ≤ e.2.1.val ∧ e.2.1.val < e.2.2.val ∧ e.1 = sw p e.2.1 e.2.2 := by
  unfold edgeList
  rw [(List.mergeSort_perm _ _).mem_iff]
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
  constructor
  · rintro ⟨a, b, hb⟩
    split_ifs at hb with hc
    · simp only [Option.some.injEq] at hb
      subst hb
      exact ⟨ne_depot.1 hc.1, hc.2.2, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨e.2.1, e.2.2, ?_⟩
    rw [if_pos ⟨ne_depot.2 h1, ne_depot.2 (by omega), h2⟩]
    congr 1
    exact Prod.ext h3.symm rfl

private lemma edgeList_nodup : (edgeList p).Nodup := by
  unfold edgeList
  refine (List.mergeSort_perm _ _).nodup_iff.2 ?_
  refine List.nodup_flatMap.2 ⟨fun a _ => ?_, (List.nodup_finRange _).pairwise_of_forall_ne ?_⟩
  · refine List.Nodup.filterMap ?_ (List.nodup_finRange _)
    intro b b' e hb hb'
    split_ifs at hb hb' <;> simp_all
    rw [← hb'] at hb; simp only [Prod.mk.injEq] at hb; exact hb.2.2
  · intro a _ a' _ haa' e he1 he2
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at he1 he2
    obtain ⟨b, hb⟩ := he1
    obtain ⟨b', hb'⟩ := he2
    split_ifs at hb hb' <;> simp_all
    rw [← hb'] at hb
    simp at hb
    exact haa' hb.2.1

private lemma sw_nn (a b : Fin p.n) : 0 ≤ sw p a b := le_min (p.hc_nn a b) (p.hc_nn b a)

open Classical in
private lemma sorted_sort (l : List (Edge p)) :
    (l.mergeSort (fun a b => decide (edgeLe p a b))).Pairwise (fun e g => e.1 ≤ g.1) := by
  refine (List.pairwise_mergeSort (le := fun a b : Edge p => decide (edgeLe p a b))
    ?_ ?_ l).imp ?_
  · intro a b c h1 h2
    simp only [decide_eq_true_eq, edgeLe] at *
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · left; linarith
    · left; linarith
    · left; linarith
    · right; refine ⟨h1.trans h2, ?_⟩
      rcases h1' with h1' | ⟨h1', h1''⟩ <;> rcases h2' with h2' | ⟨h2', h2''⟩
      · left; exact h1'.trans h2'
      · left; rw [← h2']; exact h1'
      · left; rw [h1']; exact h2'
      · right; exact ⟨h1'.trans h2', h1''.trans h2''⟩
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq, edgeLe]
    rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · left; left; exact h1
    · rcases lt_trichotomy a.2.1 b.2.1 with h2 | h2 | h2
      · left; right; exact ⟨h1, Or.inl h2⟩
      · rcases le_total a.2.2 b.2.2 with h3 | h3
        · left; right; exact ⟨h1, Or.inr ⟨h2, h3⟩⟩
        · right; right; exact ⟨h1.symm, Or.inr ⟨h2.symm, h3⟩⟩
      · right; right; exact ⟨h1.symm, Or.inl h2⟩
    · right; left; exact h1
  · intro a b hab
    simp only [decide_eq_true_eq, edgeLe] at hab
    rcases hab with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le

private lemma mst_le (h : Feasible p v) :
    mstCost p ≤ ∑ i ∈ Pn h, sw p i (nxt h i) := by
  let Good : St p → List (Edge p) → Prop := fun s R =>
    (∀ e ∈ R, e ∈ edgeList p) ∧ ((offD p).image s.1).card + s.2.2 = p.n - 1 ∧
    (∀ i ∈ Pn h, ed h i ∉ R → s.1 i = s.1 (nxt h i) ∨ p.n - 2 ≤ s.2.2)
  have hoff : (offD p).card = p.n - 1 := by
    unfold offD
    rw [Finset.filter_ne' univ (depot p), Finset.card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
  have hne : (offD p).Nonempty := ⟨nxt h (depot p), mem_offD.2 (nxt_ne h _)⟩
  have edge_off : ∀ e ∈ edgeList p, e.2.1 ∈ offD p ∧ e.2.2 ∈ offD p := by
    intro e he
    obtain ⟨h1, h2, _⟩ := (mem_edgeList e).1 he
    exact ⟨mem_offD.2 (ne_depot.2 h1), mem_offD.2 (ne_depot.2 (by omega))⟩
  have hpres : ∀ s e R, Good s (e :: R) → Good (kstep p s e) R := by
    rintro s e R ⟨hE, hC, hG⟩
    obtain ⟨ha, hb⟩ := edge_off e (hE e List.mem_cons_self)
    refine ⟨fun g hg => hE g (List.mem_cons_of_mem _ hg), ?_, ?_⟩
    · unfold kstep
      split_ifs with hc
      · have := merge_card s.1 e.2.1 e.2.2 ha hb hc
        simp only
        omega
      · exact hC
    · intro i hi hni
      by_cases hei : ed h i = e
      · have key : (kstep p s e).1 e.2.1 = (kstep p s e).1 e.2.2 := by
          unfold kstep
          split_ifs with hc
          · simp
          · push_neg at hc; exact hc
        have c := ed_cases h i
        rw [hei] at c
        rcases c with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [a1, a2] at key
        · left; exact key
        · left; exact key.symm
      · have hnot : ed h i ∉ e :: R := by
          simp only [List.mem_cons, not_or]; exact ⟨hei, hni⟩
        obtain ⟨a, _, _, hcnt⟩ := step_acc s e
        rcases hG i hi hnot with k | k
        · left
          unfold kstep
          split_ifs
          · simp only [k]
          · exact k
        · right; rw [hcnt]; omega
  have hbound : ∀ s R, Good s R → (s.2.2 : ℝ) ≤ (p.n : ℝ) - 2 ∧
      (p.n : ℝ) - 2 - s.2.2 ≤ ((R.filter (isPe h)).length : ℝ) := by
    rintro s R ⟨hE, hC, hG⟩
    have hn := p.hn
    have hpos : 0 < ((offD p).image s.1).card := Finset.card_pos.2 (hne.image _)
    have hL : s.2.2 ≤ p.n - 2 := by omega
    have hL' : (s.2.2 : ℝ) ≤ (p.n : ℝ) - 2 := by
      have : ((s.2.2 : ℕ) : ℝ) ≤ ((p.n - 2 : ℕ) : ℝ) := by exact_mod_cast hL
      rw [Nat.cast_sub (by omega)] at this
      simpa using this
    refine ⟨hL', ?_⟩
    by_cases hcn : p.n - 2 ≤ s.2.2
    · have : ((p.n - 2 : ℕ) : ℝ) ≤ (s.2.2 : ℝ) := by exact_mod_cast hcn
      rw [Nat.cast_sub (by omega)] at this
      have : (0 : ℝ) ≤ ((R.filter (isPe h)).length : ℝ) := Nat.cast_nonneg _
      push_cast at *
      linarith
    · have hcr := cross h s.1 (offD p) (subset_refl _)
        ⟨nxt h (depot p), mem_offD.2 (nxt_ne h _)⟩ (fun a _ hna => mem_offD.2 hna)
      set C := (offD p).filter (fun i => nxt h i ≠ depot p ∧ s.1 i ≠ s.1 (nxt h i)) with hCdef
      have hsubC : C.image (ed h) ⊆ (R.filter (isPe h)).toFinset := by
        intro e he
        obtain ⟨i, hiC, rfl⟩ := Finset.mem_image.1 he
        rw [hCdef, Finset.mem_filter] at hiC
        have hiP : i ∈ Pn h := by unfold Pn; rw [Finset.mem_filter]; exact ⟨hiC.1, hiC.2.1⟩
        have hin : ed h i ∈ R := by
          by_contra hn'
          rcases hG i hiP hn' with k | k
          · exact hiC.2.2 k
          · exact hcn k
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨hin, isPe_ed h i⟩
      have h1 := Finset.card_le_card hsubC
      rw [Finset.card_image_of_injective _ (fun a b e => ed_inj h e)] at h1
      have h2 := List.toFinset_card_le (R.filter (isPe h))
      have : p.n - 2 - s.2.2 ≤ (R.filter (isPe h)).length := by omega
      have : (((p.n - 2 - s.2.2 : ℕ)) : ℝ) ≤ ((R.filter (isPe h)).length : ℝ) := by
        exact_mod_cast this
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
      push_cast at this
      linarith
  have hsorted : (edgeList p).Pairwise (fun e g => e.1 ≤ g.1) := by
    unfold edgeList
    exact sorted_sort _
  have hinit : Good (fun w => w, 0, 0) (edgeList p) := by
    refine ⟨fun e he => he, by simp [hoff], ?_⟩
    intro i hi hni
    exfalso
    apply hni
    unfold Pn at hi
    rw [Finset.mem_filter, mem_offD] at hi
    rw [mem_edgeList]
    unfold ed
    split_ifs with hlt
    · exact ⟨ne_depot.1 hi.1, hlt, rfl⟩
    · have hne : (nxt h i).val ≠ i.val := fun e => nxt_ne h i (Fin.ext e)
      have hlt' : ¬ i.val < (nxt h i).val := hlt
      refine ⟨ne_depot.1 hi.2, ?_, rfl⟩
      show (nxt h i).val < i.val
      omega
  have habel := abel (isPe h) Good hpres hbound (edgeList p) (fun w => w, 0, 0) 0 hsorted
    (fun e he => by rw [((mem_edgeList e).1 he).2.2]; exact sw_nn _ _) hinit
  have h1 : mstCost p ≤ (((edgeList p).filter (isPe h)).map (·.1)).sum := by
    norm_num at habel
    have hf := fold_proj (edgeList p) ((fun w => w), 0, 0)
    have : mstCost p = ((edgeList p).foldl (kstep p) ((fun w => w), 0, 0)).2.1 := by
      unfold mstCost
      have := congrArg Prod.snd hf
      simpa using this
    rw [this]
    exact habel
  refine h1.trans ?_
  rw [← List.sum_toFinset _ (edgeList_nodup.filter _)]
  have hsub : ((edgeList p).filter (isPe h)).toFinset ⊆ (Pn h).image (ed h) := by
    rintro ⟨w, a, b⟩ he
    rw [List.mem_toFinset, List.mem_filter] at he
    obtain ⟨hm, hP⟩ := he
    obtain ⟨h1, h2, h3⟩ := (mem_edgeList _).1 hm
    simp only at h1 h2 h3
    subst h3
    simp only [isPe, decide_eq_true_eq] at hP
    rw [Finset.mem_image]
    rcases hP with hab | hba
    · refine ⟨a, ?_, ?_⟩
      · unfold Pn; rw [Finset.mem_filter, mem_offD, hab]
        exact ⟨ne_depot.2 h1, ne_depot.2 (by omega)⟩
      · unfold ed; rw [hab, if_pos (show a < b from h2)]
    · refine ⟨b, ?_, ?_⟩
      · unfold Pn; rw [Finset.mem_filter, mem_offD, hba]
        exact ⟨ne_depot.2 (by omega), ne_depot.2 h1⟩
      · unfold ed; rw [hba, if_neg (show ¬ b < a from fun hh => by
          have : b.val < a.val := hh
          omega)]
  calc ∑ e ∈ ((edgeList p).filter (isPe h)).toFinset, e.1
      ≤ ∑ e ∈ (Pn h).image (ed h), e.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e he _ => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
          rw [ed_fst]; exact sw_nn _ _)
    _ = ∑ i ∈ Pn h, (ed h i).1 := Finset.sum_image (fun a _ b _ e => ed_inj h e)
    _ = ∑ i ∈ Pn h, sw p i (nxt h i) := Finset.sum_congr rfl (fun i _ => ed_fst h i)

end Kruskal

/-! ### The 1-tree bound -/

section Global

variable {p : Params} {v : Vars p}

/-- Sum of the two smallest entries of a list of reals (multiset sense). -/
private noncomputable def twoSmallest (l : List ℝ) : ℝ :=
  (l.mergeSort (fun a b => decide (a ≤ b))).getD 0 0 + (l.mergeSort (fun a b => decide (a ≤ b))).getD 1 0

private lemma two_le (l r : List ℝ) (x y : ℝ) (hp : l.Perm (x :: y :: r)) :
    twoSmallest l ≤ x + y := by
  unfold twoSmallest
  set m := l.mergeSort (fun a b => decide (a ≤ b)) with hm
  have hmp : m.Perm (x :: y :: r) := (List.mergeSort_perm _ _).trans hp
  have hms : m.Pairwise (fun a b => a ≤ b) := by
    have := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
      (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; linarith)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b) l
    simpa using this
  have hx : x ∈ m := hmp.mem_iff.2 (by simp)
  have hy : y ∈ m.erase x := (hmp.erase x).mem_iff.2 (by simp)
  have hlen : 2 ≤ m.length := by rw [hmp.length_eq]; simp
  obtain ⟨a, b, rest, hab⟩ : ∃ a b rest, m = a :: b :: rest := by
    match m, hlen with
    | a :: b :: rest, _ => exact ⟨a, b, rest, rfl⟩
  rw [hab] at hms hx hy ⊢
  ·
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    simp only [List.pairwise_cons, List.mem_cons] at hms
    have hax : a ≤ x := by
      simp only [List.mem_cons] at hx
      rcases hx with e | e | e
      · rw [e]
      · rw [e]; exact hms.1 b (Or.inl rfl)
      · exact hms.1 x (Or.inr e)
    have hya : y ∈ a :: b :: rest := List.mem_of_mem_erase hy
    have hay : a ≤ y := by
      simp only [List.mem_cons] at hya
      rcases hya with e | e | e
      · rw [e]
      · rw [e]; exact hms.1 b (Or.inl rfl)
      · exact hms.1 y (Or.inr e)
    by_cases hxa : x = a
    · subst hxa
      rw [List.erase_cons_head] at hy
      simp only [List.mem_cons] at hy
      have : b ≤ y := by
        rcases hy with e | e
        · rw [e]
        · exact hms.2.1 y e
      linarith
    · have : b ≤ x := by
        simp only [List.mem_cons] at hx
        rcases hx with e | e | e
        · exact absurd e hxa
        · rw [e]
        · exact hms.2.1 x e
      linarith

private lemma others_perm (i s q : Fin p.n) (hs : s ≠ i) (hq : q ≠ i) (hsq : s ≠ q) :
    ∃ r, ((List.finRange p.n).filter (fun j => decide (j ≠ i))).Perm (s :: q :: r) := by
  set l := (List.finRange p.n).filter (fun j => decide (j ≠ i))
  have hs' : s ∈ l := by simp [l, hs]
  have hq' : q ∈ l.erase s := (List.mem_erase_of_ne (Ne.symm hsq)).2 (by simp [l, hq])
  exact ⟨(l.erase s).erase q,
    (List.perm_cons_erase hs').trans (List.Perm.cons _ (List.perm_cons_erase hq'))⟩

private lemma tree_le (h : Feasible p v) : oneTreeLB p ≤ obj p v := by
  have hm := mst_le h
  set D := depot p
  obtain ⟨r, hr⟩ := others_perm D (nxt h D) (prv h D) (nxt_ne h D) (prv_ne h D)
    (nxt_ne_prv h D)
  have ht := two_le _ _ _ _ (hr.map (fun j => sw p D j))
  have h1 : sw p D (nxt h D) ≤ p.c D (nxt h D) := min_le_left _ _
  have h2 : sw p D (prv h D) ≤ p.c (prv h D) D := min_le_right _ _
  have h3 : ∑ i ∈ Pn h, sw p i (nxt h i) ≤ ∑ i ∈ Pn h, p.c i (nxt h i) :=
    Finset.sum_le_sum (fun i _ => min_le_left _ _)
  have hpn : Pn h = (univ.erase D).erase (prv h D) := by
    ext i
    have key : nxt h i = D ↔ i = prv h D :=
      ⟨fun e => nxt_inj h (e.trans (nxt_prv h _).symm), fun e => e ▸ nxt_prv h _⟩
    simp only [Pn, offD, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro ⟨a, b⟩; exact ⟨fun e => b (key.2 e), a⟩
    · rintro ⟨a, b⟩; exact ⟨b, fun e => a (key.1 e)⟩
  have hsplit : obj p v = p.c D (nxt h D) + (p.c (prv h D) D + ∑ i ∈ Pn h, p.c i (nxt h i)) := by
    rw [obj_eq h, ← Finset.add_sum_erase univ _ (mem_univ D),
      ← Finset.add_sum_erase (univ.erase D) _ (mem_erase.2 ⟨prv_ne h D, mem_univ _⟩),
      nxt_prv, hpn]
  have hlb : oneTreeLB p = mstCost p + twoSmallest
      (((List.finRange p.n).filter (fun j => decide (j ≠ depot p))).map
        (fun j => sw p (depot p) j)) := by
    unfold oneTreeLB twoSmallest incidentSorted sw
    rw [add_assoc]
  linarith

end Global

/-! ### Near sets -/

section Near

variable {p : Params}

private lemma outRank_lt (i j k : Fin p.n) (hj : j ≠ i) (hk : k ≠ i)
    (hlt : p.c i j < p.c i k ∨ (p.c i j = p.c i k ∧ j < k)) :
    outRank p i j < outRank p i k := by
  classical
  unfold outRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hj, hlt⟩
    · simp
  · intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
    refine ⟨hj'.1, ?_⟩
    rcases hj'.2 with h1 | ⟨h1, h1'⟩ <;> rcases hlt with h2 | ⟨h2, h2'⟩
    · left; linarith
    · left; linarith
    · left; linarith
    · right; exact ⟨h1.trans h2, h1'.trans h2'⟩

private lemma outRank_inj (i j k : Fin p.n) (hj : j ≠ i) (hk : k ≠ i)
    (e : outRank p i j = outRank p i k) : j = k := by
  by_contra hjk
  rcases lt_trichotomy (p.c i j) (p.c i k) with h1 | h1 | h1
  · have := outRank_lt i j k hj hk (Or.inl h1); omega
  · rcases lt_or_gt_of_ne hjk with h2 | h2
    · have := outRank_lt i j k hj hk (Or.inr ⟨h1, h2⟩); omega
    · have := outRank_lt i k j hk hj (Or.inr ⟨h1.symm, h2⟩); omega
  · have := outRank_lt i k j hk hj (Or.inl h1); omega

private lemma nearSet_card (i : Fin p.n) (k : ℕ) : (nearSet p i k).card ≤ k + 1 := by
  classical
  unfold nearSet
  have h1 : (Finset.univ.filter fun j : Fin p.n => j ≠ i ∧ outRank p i j < k).card ≤ k := by
    have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun j : Fin p.n => j ≠ i ∧ outRank p i j < k)
      (t := Finset.range k) (outRank p i)
      (fun j hj => by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj
        simp [hj.2])
      (fun j hj j' hj' e => by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj hj'
        exact outRank_inj i j j' hj.1 hj'.1 e)
    simpa using this
  have := Finset.card_insert_le i (Finset.univ.filter fun j : Fin p.n => j ≠ i ∧ outRank p i j < k)
  omega

end Near

/-! ### The theorem -/

private lemma dl2 {p : Params} {v : Vars p} (h : Feasible p v) {a b : Fin p.n}
    (ha : a ≠ depot p) (hb : b ≠ depot p) :
    v.u a - v.u b + (p.n : ℤ) * v.x a b + ((p.n : ℤ) - 2) * v.x b a ≤ (p.n : ℤ) - 1 := by
  have a1 := h.hu_lo a ha
  have a2 := h.hu_hi a ha
  have b1 := h.hu_lo b hb
  have b2 := h.hu_hi b hb
  rw [x_eq h a b, x_eq h b a]
  split_ifs with e1 e2 e2
  · exfalso; exact no2 h a (by rw [← e1, ← e2])
  · have := u_nxt h (show nxt h a ≠ depot p by rw [← e1]; exact hb)
    rw [← e1] at this; omega
  · have := u_nxt h (show nxt h b ≠ depot p by rw [← e2]; exact ha)
    rw [← e2] at this; omega
  · omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hn := p.hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j _
    rw [x_eq h (depot p) j, x_eq h j (depot p)]
    split_ifs with e1 e2
    · exfalso; exact no2 h (depot p) (by rw [← e1, ← e2])
    all_goals omega
  · intro j hj
    have a1 := h.hu_lo j hj
    have a2 := h.hu_hi j hj
    rw [x_eq h (depot p) j]
    split_ifs with e
    · have := u_nxt h (show nxt h (depot p) ≠ depot p by rw [← e]; exact hj)
      rw [← e, h.hu_depot] at this; omega
    · omega
  · intro j hj
    have a1 := h.hu_lo j hj
    have a2 := h.hu_hi j hj
    rw [x_eq h j (depot p)]
    split_ifs with e
    · have := u_last h e.symm; omega
    · omega
  · intro a b _ hab
    have hnd : a ≠ depot p ∧ b ≠ depot p := by
      rcases hab with hab | hab
      · exact ⟨hab.1, hab.2.1⟩
      · exact ⟨hab.2.1, hab.1⟩
    exact ⟨dl2 h hnd.1 hnd.2, dl2 h hnd.2 hnd.1⟩
  · intro i
    have hc := nearSet_card (p := p) i 2
    have hne : (nearSet p i 2).Nonempty := ⟨i, by unfold nearSet; exact mem_insert_self _ _⟩
    have := dfj h (nearSet p i 2) hne (by omega)
    simp only [Finset.filter_ne'] at this
    have h2 : ((nearSet p i 2).card : ℤ) ≤ 3 := by exact_mod_cast (by omega : (nearSet p i 2).card ≤ 3)
    linarith
  · intro hlt i
    have hc := nearSet_card (p := p) i 7
    have hne : (nearSet p i 7).Nonempty := ⟨i, by unfold nearSet; exact mem_insert_self _ _⟩
    have := dfj h (nearSet p i 7) hne (by omega)
    simp only [Finset.filter_ne'] at this
    exact this
  · have := tree_le h
    linarith
