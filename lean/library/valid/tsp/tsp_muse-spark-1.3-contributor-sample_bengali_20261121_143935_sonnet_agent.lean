/- LIBRARY LABELS
name:       tsp_muse-spark-1.3-contributor-sample_bengali_20261121_143935_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_muse-spark-1.3-contributor-sample_bengali_20261121_143935_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       We combine three ultra-light valid strengthenings: a Held-Karp 1-tree lower bound on w=min(c_ij,c_ji) optimized by subgradient on node potentials added as one objective cut sum c*x>=HK, which is valid because every tour is a 1-tree with degree 2 so L(pi)=1-tree(c+pi)-2sum pi lower-bounds any directed tour; depot linking u_i+(n-2)x_1i<=n, u_i-(n-2)x_i1>=2, x_1i+u_i>=3, x_i1-u_i>=1-n, valid because ...
families:   depot position bounds; objective lower bound; 2-cycle elimination; subtour on node sets
labels:     depot-linking MTZ position bounds; Held-Karp 1-tree lower bound on objective; 2-cycle elimination (x_ij + x_ji <= 1) on nearest neighbours; subtour elimination (DFJ) on node sets; lifted MTZ bounds at the depot; subgradient Lagrangian (Held-Karp) bound with potentials
techniques: each city has exactly one successor since a binary row sums to 1; successor map is injective and hence bijective by in-degree constraints; MTZ positions increase by exactly 1 along the tour, proved by telescoping sum of nonnegative slacks; a set closed under successor contains the depot and has at least n cities; a proper subset has strictly fewer internal arcs than its size, giving the DFJ bound |S|-1; no 2-cycle because {i, next i} closed would have size 2 < n; case split on depot arc binaries x(depot,i) and x(i,depot) fixing u_i to 2, n, at least 3 or at most n-1; a 1-tree (MST plus two cheapest depot edges) with potentials is at most the tour cost, via foldl invariant on the depot scan
summary:    The cut bundles depot-linking MTZ bounds, a Held-Karp lower bound on the objective, 2-cycle elimination on nearest-neighbour pairs and subtour-elimination style constraints, all valid for every feasible tour. The proof extracts the successor permutation from the binaries, shows MTZ positions are exactly 1..n along it, derives closure/cardinality facts for subtours and depot bounds by case analysis, and bounds the Held-Karp value by comparing the 1-tree with the tour via scan invariants.
lines:      1092 (proof part 932)
prover:     sonnet agent   source: tsp_muse-spark-1.3-contributor-sample_bengali_20261121_143935_sonnet_agent   added: 2026-11-30
lemmas:
  def hkSecond (p : Params) : Fin p.n := ⟨1, by have := p.hn; omega⟩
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
  lemma no2 (h : Feasible p v) (i : Fin p.n) : nxt h (nxt h i) ≠ i
  lemma nxt_prv (h : Feasible p v) (i : Fin p.n) : nxt h (prv h i) = i
  lemma prv_ne (h : Feasible p v) (i : Fin p.n) : prv h i ≠ i
  lemma nxt_ne_prv (h : Feasible p v) (i : Fin p.n) : nxt h i ≠ prv h i
  lemma obj_eq (h : Feasible p v) : obj p v = ∑ i, p.c i (nxt h i)
  lemma lk1 (h : Feasible p v) (i : Fin p.n) (hi : i ≠ depot p)
  lemma neigh_ne (p : Params) (i j : Fin p.n) (hj : j ∈ hkNeigh p i) : j ≠ i
  lemma neigh_nodup (p : Params) (i : Fin p.n) : (hkNeigh p i).Nodup
  lemma neigh_len (p : Params) (i : Fin p.n) : (hkNeigh p i).length = min 5 (p.n - 1)
  lemma hw_comm (pi : Fin p.n → ℝ) (a b : Fin p.n) : hw p pi a b = hw p pi b a
  def offD (p : Params) : Finset (Fin p.n) := Finset.univ.erase (depot p)
  lemma mem_offD {i : Fin p.n} : i ∈ offD p ↔ i ≠ depot p := by simp [offD]
  lemma card_offD (p : Params) : (offD p).card = p.n - 1 := by simp [offD]
  lemma sec_ne_dep : hkSecond p ≠ depot p
  lemma foldl_inv {α β : Type*} [DecidableEq α] (f : β → α → β)
  lemma ereal_aux {b1 b2 : EReal} {a c : ℝ} (h12 : b1 ≤ b2) (hb1 : b1 ≠ ⊥)
  lemma dep_scan (pi : Fin p.n → ℝ) {k1 k2 : Fin p.n} (h1 : k1 ≠ depot p)
  def PInv (pi : Fin p.n → ℝ) (s : PrimState p) (A : Finset (Fin p.n)) : Prop
  lemma pick_spec (s : PrimState p)
  lemma prim_step (pi : Fin p.n → ℝ) (s : PrimState p) (A : Finset (Fin p.n))
  lemma prim_init (pi : Fin p.n → ℝ)
  def Redge (g : Fin p.n → Fin p.n) (J : Finset (Fin p.n)) (a b : Fin p.n) : Prop
  lemma Redge_symm (g : Fin p.n → Fin p.n) (J : Finset (Fin p.n))
  lemma first_entry (g : Fin p.n → Fin p.n) (J A : Finset (Fin p.n)) {k a : Fin p.n}
  lemma reroute (g : Fin p.n → Fin p.n) (J A : Finset (Fin p.n)) {v y z i0 : Fin p.n}
  lemma exchange (pi : Fin p.n → ℝ) (g : Fin p.n → Fin p.n) (A J : Finset (Fin p.n))
  lemma prim_bound (pi : Fin p.n → ℝ) (g : Fin p.n → Fin p.n)
  lemma reach_tour {v : Vars p} (h : Feasible p v)
  lemma hk_le {v : Vars p} (h : Feasible p v) (pi : Fin p.n → ℝ)
  lemma hkStep_best (ub : ℝ) (s : HKState p)
  lemma best_inv {v : Vars p} (h : Feasible p v) (ub : ℝ)
  lemma hk_best {v : Vars p} (h : Feasible p v)
  lemma pair_le (h : Feasible p v) {i j : Fin p.n} (hij : i ≠ j)
  lemma triple_le (h : Feasible p v) {i a b : Fin p.n} (hia : i ≠ a) (hib : i ≠ b)
  lemma list_sum_eq {n : ℕ} (L : List (Fin n)) (hL : L.Nodup) (f : Fin n → Fin n → ℤ)
  lemma five_le (h : Feasible p v) (L : List (Fin p.n)) (hL : L.Nodup) (hlen : L.length = 5)
  lemma three_le (h : Feasible p v) (i : Fin p.n) (N : List (Fin p.n)) (hl : 3 ≤ N.length)
  lemma five_neigh (h : Feasible p v) (i : Fin p.n) (N : List (Fin p.n))
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

open Classical

/-- Symmetrised cost `w i j = min (c i j) (c j i)` (the Python matrix `W`). -/
noncomputable def hkW (p : Params) (i j : Fin p.n) : ℝ := min (p.c i j) (p.c j i)

/-- City 2 of the Python model (index 1). -/
def hkSecond (p : Params) : Fin p.n := ⟨1, by have := p.hn; omega⟩

/-- State of the nearest-neighbour heuristic that computes `UB`. -/
structure NNState (p : Params) where
  cur : Fin p.n
  rem : Finset (Fin p.n)
  ub : ℝ

/-- Next city of the greedy tour: first strict minimum of `c cur j` over `j` in `rem`. -/
noncomputable def nnPick (p : Params) (s : NNState p) : Option (Fin p.n) :=
  (List.finRange p.n).foldl
    (fun acc j => if j ∈ s.rem ∧ Option.elim acc True (fun b => p.c s.cur j < p.c s.cur b)
      then some j else acc) none

/-- One iteration of the greedy `while rem` loop. -/
noncomputable def nnStep (p : Params) (s : NNState p) : NNState p :=
  match nnPick p s with
  | none => s
  | some nx => ⟨nx, s.rem.erase nx, s.ub + p.c s.cur nx⟩

/-- The greedy tour cost `UB`, including the return arc to the depot. -/
noncomputable def hkUB (p : Params) : ℝ :=
  let s := (nnStep p)^[p.n - 1] ⟨depot p, Finset.univ.erase (depot p), 0⟩
  s.ub + p.c s.cur (depot p)

/-- State of Prim's algorithm on cities 2..N. -/
structure PrimState (p : Params) where
  tree : Finset (Fin p.n)
  mind : Fin p.n → EReal
  parv : Fin p.n → Option (Fin p.n)
  mst : ℝ
  deg : Fin p.n → ℤ

/-- Vertex chosen by Prim: first strict minimum of `mind` among non-tree cities other than the depot. -/
noncomputable def primPick (p : Params) (s : PrimState p) : Option (Fin p.n) :=
  (List.finRange p.n).foldl
    (fun acc k => if k ≠ depot p ∧ k ∉ s.tree ∧ s.mind k < Option.elim acc ⊤ s.mind
      then some k else acc) none

/-- One iteration of Prim's main loop for potentials `pi`. -/
noncomputable def primStep (p : Params) (pi : Fin p.n → ℝ) (s : PrimState p) : PrimState p :=
  match primPick p s with
  | none => s
  | some v =>
    { tree := insert v s.tree
      mind := fun k =>
        if k ≠ depot p ∧ k ∉ insert v s.tree ∧
            (((hkW p v k + pi v + pi k : ℝ)) : EReal) < s.mind k
        then (((hkW p v k + pi v + pi k : ℝ)) : EReal) else s.mind k
      parv := fun k =>
        if k ≠ depot p ∧ k ∉ insert v s.tree ∧
            (((hkW p v k + pi v + pi k : ℝ)) : EReal) < s.mind k
        then some v else s.parv k
      mst := s.mst + (match s.parv v with
        | none => 0
        | some _ => (s.mind v).toReal)
      deg := fun k => s.deg k + (match s.parv v with
        | none => 0
        | some q => (if k = v then 1 else 0) + (if k = q then 1 else 0)) }

/-- Result of the scan over the depot's two cheapest modified edges. -/
structure DepState (p : Params) where
  b1 : EReal
  b2 : EReal
  n1 : Option (Fin p.n)
  n2 : Option (Fin p.n)

/-- The loop choosing `b1, b2, nn1, nn2` for the depot. -/
noncomputable def hkDepScan (p : Params) (pi : Fin p.n → ℝ) : DepState p :=
  (List.finRange p.n).foldl
    (fun acc k =>
      if k = depot p then acc
      else
        if (((hkW p (depot p) k + pi (depot p) + pi k : ℝ)) : EReal) < acc.b1 then
          ⟨(((hkW p (depot p) k + pi (depot p) + pi k : ℝ)) : EReal), acc.b1, some k, acc.n1⟩
        else if (((hkW p (depot p) k + pi (depot p) + pi k : ℝ)) : EReal) < acc.b2 then
          ⟨acc.b1, (((hkW p (depot p) k + pi (depot p) + pi k : ℝ)) : EReal), acc.n1, some k⟩
        else acc)
    ⟨⊤, ⊤, none, none⟩

/-- The 1-tree: its weight `mst` (with the depot edges) and the degrees `deg`. -/
noncomputable def hkOneTree (p : Params) (pi : Fin p.n → ℝ) : ℝ × (Fin p.n → ℤ) :=
  let s := (primStep p pi)^[p.n - 1]
    ⟨∅, fun k => if k = hkSecond p then 0 else ⊤, fun _ => none, 0, fun _ => 0⟩
  let d := hkDepScan p pi
  (s.mst + d.b1.toReal + d.b2.toReal,
   fun k => (if k = depot p then 2 else s.deg k)
     + (if d.n1 = some k then 1 else 0) + (if d.n2 = some k then 1 else 0))

/-- State of the subgradient loop. -/
structure HKState (p : Params) where
  pi : Fin p.n → ℝ
  best : EReal
  alpha : ℝ
  noimp : ℕ
  done : Prop

/-- One iteration of `for it in range(60)` of the subgradient loop (no-op once a `break` happened). -/
noncomputable def hkStep (p : Params) (ub : ℝ) (s : HKState p) : HKState p :=
  if s.done then s else
  let t := hkOneTree p s.pi
  let LB : ℝ := t.1 - 2 * ∑ i, s.pi i
  let imp : Prop := s.best < (LB : EReal)
  let best' : EReal := if imp then (LB : EReal) else s.best
  let noimp1 : ℕ := if imp then 0 else s.noimp + 1
  let halve : Prop := ¬ imp ∧ 12 ≤ noimp1
  let alpha' : ℝ := if halve then s.alpha * (1 / 2) else s.alpha
  let noimp' : ℕ := if halve then 0 else noimp1
  let brk : Prop := halve ∧ alpha' < 1 / 20
  let norm2 : ℤ := ∑ i, (t.2 i - 2) ^ 2
  if brk ∨ norm2 = 0 ∨ ¬ (LB < ub) then
    { pi := s.pi, best := best', alpha := alpha', noimp := noimp', done := True }
  else
    { pi := fun i => if i = depot p then s.pi i
        else s.pi i + alpha' * (ub - LB) / (norm2 : ℝ) * ((t.2 i - 2 : ℤ) : ℝ)
      best := best', alpha := alpha', noimp := noimp', done := False }

/-- The Held-Karp bound `bestLB` after the 60 iterations of the subgradient loop. -/
noncomputable def hkBest (p : Params) : EReal :=
  ((hkStep p (hkUB p))^[60] ⟨fun _ => 0, ⊥, 2, 0, False⟩).best

/-- The (up to) 5 nearest neighbours of `i` for `W`, ties broken by index (stable sort). -/
noncomputable def hkNeigh (p : Params) (i : Fin p.n) : List (Fin p.n) :=
  (((List.finRange p.n).filter (fun j => j ≠ i)).insertionSort
    (fun a b => hkW p i a ≤ hkW p i b)).take 5

/-- All constraints added by the Python cut code (the `N == 2` branch never applies since `n ≥ 4`). -/
noncomputable def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i : Fin p.n, i ≠ depot p →
    v.u i + ((p.n : ℤ) - 2) * v.x (depot p) i ≤ (p.n : ℤ) ∧
    v.u i - ((p.n : ℤ) - 2) * v.x i (depot p) ≥ 2 ∧
    v.x (depot p) i + v.u i ≥ 3 ∧
    v.x i (depot p) - v.u i ≥ 1 - (p.n : ℤ)) ∧
  (obj p v ≥ (hkBest p).toReal - 1 / 1000000) ∧
  (∀ i : Fin p.n, ∀ j ∈ hkNeigh p i, v.x i j + v.x j i ≤ 1) ∧
  (3 < p.n → ∀ i : Fin p.n,
    v.x i ((hkNeigh p i).getD 0 i) + v.x i ((hkNeigh p i).getD 1 i)
      + v.x ((hkNeigh p i).getD 0 i) i + v.x ((hkNeigh p i).getD 0 i) ((hkNeigh p i).getD 1 i)
      + v.x ((hkNeigh p i).getD 1 i) i + v.x ((hkNeigh p i).getD 1 i) ((hkNeigh p i).getD 0 i)
      ≤ 2) ∧
  (5 < p.n → ∀ i : Fin p.n,
    ((([i, (hkNeigh p i).getD 0 i, (hkNeigh p i).getD 1 i, (hkNeigh p i).getD 2 i,
        (hkNeigh p i).getD 3 i].product
        [i, (hkNeigh p i).getD 0 i, (hkNeigh p i).getD 1 i, (hkNeigh p i).getD 2 i,
        (hkNeigh p i).getD 3 i]).filter (fun pq => pq.1 ≠ pq.2)).map
        (fun pq => v.x pq.1 pq.2)).sum ≤ 4)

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

/-- Same bound with the full inner sum (the diagonal terms are 0). -/
private lemma dfj' (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
    (hlt : S.card < p.n) :
    ∑ a ∈ S, ∑ b ∈ S, v.x a b ≤ (S.card : ℤ) - 1 := by
  refine le_trans (le_of_eq ?_) (dfj h S hne hlt)
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hb : b = a
  · subst hb; simp [h.hx_self]
  · simp [hb]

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

/-! ### Depot linking -/

private lemma lk1 (h : Feasible p v) (i : Fin p.n) (hi : i ≠ depot p) :
    v.u i + ((p.n : ℤ) - 2) * v.x (depot p) i ≤ (p.n : ℤ) ∧
    v.u i - ((p.n : ℤ) - 2) * v.x i (depot p) ≥ 2 ∧
    v.x (depot p) i + v.u i ≥ 3 ∧
    v.x i (depot p) - v.u i ≥ 1 - (p.n : ℤ) := by
  have hlo := h.hu_lo i hi
  have hhi := h.hu_hi i hi
  have hn := p.hn
  -- after the depot
  have A : v.x (depot p) i = 1 → v.u i = 2 := by
    intro hx
    have e : nxt h (depot p) = i := by
      have := x_eq h (depot p) i
      rw [hx] at this
      by_contra hne
      rw [if_neg (Ne.symm hne)] at this
      omega
    have := u_nxt h (i := depot p) (by rw [e]; exact hi)
    rw [e, h.hu_depot] at this
    omega
  -- before the depot
  have B : v.x i (depot p) = 1 → v.u i = p.n := by
    intro hx
    have e : nxt h i = depot p := by
      have := x_eq h i (depot p)
      rw [hx] at this
      by_contra hne
      rw [if_neg (Ne.symm hne)] at this
      omega
    exact u_last h e
  -- not after the depot: u ≥ 3
  have C : v.x (depot p) i = 0 → 3 ≤ v.u i := by
    intro hx
    have e1 := nxt_prv h i
    have hq : prv h i ≠ depot p := by
      intro hq
      have := x_nxt h (prv h i)
      rw [e1, hq] at this
      omega
    have := u_nxt h (i := prv h i) (by rw [e1]; exact hi)
    rw [e1] at this
    have := h.hu_lo _ hq
    omega
  -- not before the depot: u ≤ n - 1
  have D : v.x i (depot p) = 0 → v.u i ≤ (p.n : ℤ) - 1 := by
    intro hx
    have hq : nxt h i ≠ depot p := by
      intro hq
      have := x_nxt h i
      rw [hq] at this
      omega
    have := u_nxt h hq
    have := h.hu_hi _ hq
    omega
  rcases h.hx_bin (depot p) i with a | a <;> rcases h.hx_bin i (depot p) with b | b
  · have := C a; have := D b; rw [a, b]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · have := C a; have := B b; rw [a, b]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · have := A a; have := D b; rw [a, b]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · have := A a; have := B b; rw [a, b]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end Tour

/-! ### Nearest neighbour lists -/

private lemma neigh_ne (p : Params) (i j : Fin p.n) (hj : j ∈ hkNeigh p i) : j ≠ i := by
  unfold hkNeigh at hj
  have h1 := List.take_subset _ _ hj
  have h2 := (List.perm_insertionSort _ _).mem_iff.1 h1
  simpa using h2

private lemma neigh_nodup (p : Params) (i : Fin p.n) : (hkNeigh p i).Nodup := by
  unfold hkNeigh
  refine List.Nodup.sublist (List.take_sublist _ _) ?_
  refine (List.perm_insertionSort _ _).nodup_iff.2 ?_
  exact (List.nodup_finRange p.n).filter _

private lemma neigh_len (p : Params) (i : Fin p.n) : (hkNeigh p i).length = min 5 (p.n - 1) := by
  unfold hkNeigh
  rw [List.length_take, (List.perm_insertionSort _ _).length_eq]
  have hnd : ((List.finRange p.n).filter (fun j => j ≠ i)).Nodup :=
    (List.nodup_finRange p.n).filter _
  have : ((List.finRange p.n).filter (fun j => j ≠ i)).length = p.n - 1 := by
    rw [← List.toFinset_card_of_nodup hnd]
    have : ((List.finRange p.n).filter (fun j => j ≠ i)).toFinset = Finset.univ.erase i := by
      ext j; simp
    rw [this, Finset.card_erase_of_mem (mem_univ _)]
    simp
  rw [this]

/-! ### Held-Karp bound: every `LB(pi)` computed by the code is at most the tour cost -/

section HK

variable {p : Params}

/-- Modified weight `w + pi_a + pi_b`. -/
private noncomputable def hw (p : Params) (pi : Fin p.n → ℝ) (a b : Fin p.n) : ℝ :=
  hkW p a b + pi a + pi b

private lemma hw_comm (pi : Fin p.n → ℝ) (a b : Fin p.n) : hw p pi a b = hw p pi b a := by
  unfold hw hkW; rw [min_comm]; ring

private def offD (p : Params) : Finset (Fin p.n) := Finset.univ.erase (depot p)

private lemma mem_offD {i : Fin p.n} : i ∈ offD p ↔ i ≠ depot p := by simp [offD]

private lemma card_offD (p : Params) : (offD p).card = p.n - 1 := by simp [offD]

private lemma sec_ne_dep : hkSecond p ≠ depot p := by
  intro e
  have := congrArg Fin.val e
  simp [hkSecond, depot] at this

private lemma foldl_inv {α β : Type*} [DecidableEq α] (f : β → α → β)
    (Q : β → Finset α → Prop) (hstep : ∀ b S a, Q b S → Q (f b a) (insert a S)) :
    ∀ (l : List α) (b : β) (S : Finset α), Q b S → Q (l.foldl f b) (S ∪ l.toFinset) := by
  intro l
  induction l with
  | nil => intro b S hQ; simpa using hQ
  | cons a l ih =>
    intro b S hQ
    have := ih (f b a) (insert a S) (hstep b S a hQ)
    have e : insert a S ∪ l.toFinset = S ∪ (a :: l).toFinset := by
      ext x; simp
    rw [e] at this
    rw [List.foldl_cons]
    exact this

private lemma ereal_aux {b1 b2 : EReal} {a c : ℝ} (h12 : b1 ≤ b2) (hb1 : b1 ≠ ⊥)
    (ha : b1 ≤ (a : EReal)) (hc : b2 ≤ (c : EReal)) : b1.toReal ≤ a ∧ b2.toReal ≤ c := by
  have t3 : b2 ≠ ⊥ := ne_bot_of_le_ne_bot hb1 h12
  constructor
  · have := EReal.toReal_le_toReal ha hb1 (EReal.coe_ne_top _)
    simpa using this
  · have := EReal.toReal_le_toReal hc t3 (EReal.coe_ne_top _)
    simpa using this

/-- The scan of the two cheapest depot edges. -/
private noncomputable def dm (p : Params) (pi : Fin p.n → ℝ) (k : Fin p.n) : EReal :=
  (((hkW p (depot p) k + pi (depot p) + pi k : ℝ)) : EReal)

private lemma dep_scan (pi : Fin p.n → ℝ) {k1 k2 : Fin p.n} (h1 : k1 ≠ depot p)
    (h2 : k2 ≠ depot p) (h12 : k1 ≠ k2) :
    (hkDepScan p pi).b1.toReal + (hkDepScan p pi).b2.toReal
      ≤ hw p pi (depot p) k1 + hw p pi (depot p) k2 := by
  let Q : DepState p → Finset (Fin p.n) → Prop := fun acc S =>
    acc.b1 ≤ acc.b2 ∧ acc.b1 ≠ ⊥ ∧ (∀ k ∈ S, k ≠ depot p → acc.b1 ≤ dm p pi k) ∧
    (∀ k ∈ S, k ≠ depot p → acc.n1 ≠ some k → acc.b2 ≤ dm p pi k)
  have hstep : ∀ (acc : DepState p) (S : Finset (Fin p.n)) (k0 : Fin p.n), Q acc S →
      Q ((fun (acc : DepState p) (k : Fin p.n) =>
        if k = depot p then acc
        else
          if dm p pi k < acc.b1 then ⟨dm p pi k, acc.b1, some k, acc.n1⟩
          else if dm p pi k < acc.b2 then ⟨acc.b1, dm p pi k, acc.n1, some k⟩
          else acc) acc k0) (insert k0 S) := by
    intro acc S k0 ⟨hle, hbot, hb, hc⟩
    dsimp only
    split_ifs with hk h1 h2
    · refine ⟨hle, hbot, fun k hk' hkd => ?_, fun k hk' hkd hn => ?_⟩
      · rcases Finset.mem_insert.1 hk' with rfl | hk'
        · exact absurd hk hkd
        · exact hb k hk' hkd
      · rcases Finset.mem_insert.1 hk' with rfl | hk'
        · exact absurd hk hkd
        · exact hc k hk' hkd hn
    · refine ⟨h1.le, EReal.coe_ne_bot _, fun k hk' hkd => ?_, fun k hk' hkd hn => ?_⟩
      · rcases Finset.mem_insert.1 hk' with rfl | hk'
        · exact le_rfl
        · exact h1.le.trans (hb k hk' hkd)
      · rcases Finset.mem_insert.1 hk' with rfl | hk'
        · exact absurd rfl hn
        · exact hb k hk' hkd
    · refine ⟨not_lt.1 h1, hbot, fun k hk' hkd => ?_, fun k hk' hkd hn => ?_⟩
      · rcases Finset.mem_insert.1 hk' with rfl | hk'
        · exact not_lt.1 h1
        · exact hb k hk' hkd
      · rcases Finset.mem_insert.1 hk' with rfl | hk'
        · exact le_rfl
        · exact h2.le.trans (hc k hk' hkd hn)
    · refine ⟨hle, hbot, fun k hk' hkd => ?_, fun k hk' hkd hn => ?_⟩
      · rcases Finset.mem_insert.1 hk' with rfl | hk'
        · exact not_lt.1 h1
        · exact hb k hk' hkd
      · rcases Finset.mem_insert.1 hk' with rfl | hk'
        · exact not_lt.1 h2
        · exact hc k hk' hkd hn
  have hinit : Q ⟨⊤, ⊤, none, none⟩ ∅ :=
    ⟨le_rfl, top_ne_bot, by simp, by simp⟩
  have H := foldl_inv _ Q hstep (List.finRange p.n) ⟨⊤, ⊤, none, none⟩ ∅ hinit
  have e : (∅ ∪ (List.finRange p.n).toFinset : Finset (Fin p.n)) = Finset.univ := by
    ext; simp
  rw [e] at H
  have H' : Q (hkDepScan p pi) Finset.univ := H
  obtain ⟨hle, hbot, hb, hc⟩ := H'
  have hb' : ∀ k, k ≠ depot p → (hkDepScan p pi).b1 ≤ dm p pi k :=
    fun k hk => hb k (Finset.mem_univ _) hk
  have hc' : ∀ k, k ≠ depot p → (hkDepScan p pi).n1 ≠ some k →
      (hkDepScan p pi).b2 ≤ dm p pi k := fun k hk hn => hc k (Finset.mem_univ _) hk hn
  by_cases hn : (hkDepScan p pi).n1 = some k2
  · have hn1 : (hkDepScan p pi).n1 ≠ some k1 := by
      rw [hn]; intro e; exact h12 (Option.some.inj e).symm
    have := ereal_aux (a := hw p pi (depot p) k2) (c := hw p pi (depot p) k1) hle hbot
      (hb' k2 h2) (hc' k1 h1 hn1)
    linarith [this.1, this.2]
  · have := ereal_aux (a := hw p pi (depot p) k1) (c := hw p pi (depot p) k2) hle hbot
      (hb' k1 h1) (hc' k2 h2 hn)
    linarith [this.1, this.2]

/-! Prim's algorithm on the cities other than the depot. -/

/-- Invariant of Prim's state when its tree is `A`. -/
private def PInv (pi : Fin p.n → ℝ) (s : PrimState p) (A : Finset (Fin p.n)) : Prop :=
  s.tree = A ∧ A ⊆ offD p ∧ hkSecond p ∈ A ∧
  ∀ k ∈ offD p, k ∉ A → ∃ j ∈ A, s.parv k = some j ∧
    s.mind k = ((hw p pi j k : ℝ) : EReal) ∧ ∀ j' ∈ A, hw p pi j k ≤ hw p pi j' k

private lemma pick_spec (s : PrimState p)
    (hex : ∃ k0, k0 ≠ depot p ∧ k0 ∉ s.tree ∧ s.mind k0 < ⊤) :
    ∃ v, primPick p s = some v ∧ v ≠ depot p ∧ v ∉ s.tree ∧ s.mind v < ⊤ ∧
      ∀ k, k ≠ depot p → k ∉ s.tree → s.mind v ≤ s.mind k := by
  let Q : Option (Fin p.n) → Finset (Fin p.n) → Prop := fun acc S =>
    (acc = none → ∀ k ∈ S, k ≠ depot p → k ∉ s.tree → ¬ s.mind k < ⊤) ∧
    (∀ b, acc = some b → b ≠ depot p ∧ b ∉ s.tree ∧ s.mind b < ⊤ ∧
       ∀ k ∈ S, k ≠ depot p → k ∉ s.tree → s.mind b ≤ s.mind k)
  have hstep : ∀ (acc : Option (Fin p.n)) (S : Finset (Fin p.n)) (k0 : Fin p.n), Q acc S →
      Q ((fun (acc : Option (Fin p.n)) (k : Fin p.n) =>
        if k ≠ depot p ∧ k ∉ s.tree ∧ s.mind k < Option.elim acc ⊤ s.mind
        then some k else acc) acc k0) (insert k0 S) := by
    intro acc S k0 ⟨hn, hs⟩
    dsimp only
    split_ifs with hc
    · obtain ⟨hd, ht, hl⟩ := hc
      refine ⟨fun e => absurd e (by simp), fun b hb => ?_⟩
      have hb : k0 = b := Option.some.inj hb
      subst hb
      cases acc with
      | none =>
        simp only [Option.elim_none] at hl
        refine ⟨hd, ht, hl, fun k hk hkd hkt => ?_⟩
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact le_rfl
        · exact le_top.trans (not_lt.1 (hn rfl k hk hkd hkt))
      | some b0 =>
        simp only [Option.elim_some] at hl
        obtain ⟨_, _, hb0, hmin⟩ := hs b0 rfl
        refine ⟨hd, ht, hl.trans hb0, fun k hk hkd hkt => ?_⟩
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact le_rfl
        · exact hl.le.trans (hmin k hk hkd hkt)
    · refine ⟨fun e => ?_, fun b hb => ?_⟩
      · intro k hk hkd hkt
        rcases Finset.mem_insert.1 hk with rfl | hk
        · intro hlt
          apply hc
          rw [e]
          exact ⟨hkd, hkt, by simpa using hlt⟩
        · exact hn e k hk hkd hkt
      · obtain ⟨hd, ht, hb0, hmin⟩ := hs b hb
        refine ⟨hd, ht, hb0, fun k hk hkd hkt => ?_⟩
        rcases Finset.mem_insert.1 hk with rfl | hk
        · by_contra hlt
          apply hc
          rw [hb]
          exact ⟨hkd, hkt, by simpa using not_le.1 hlt⟩
        · exact hmin k hk hkd hkt
  have hinit : Q none ∅ := ⟨fun _ => by simp, fun b hb => by simp at hb⟩
  have H := foldl_inv _ Q hstep (List.finRange p.n) none ∅ hinit
  have e : (∅ ∪ (List.finRange p.n).toFinset : Finset (Fin p.n)) = Finset.univ := by
    ext; simp
  rw [e] at H
  obtain ⟨hn, hs⟩ := H
  cases hr : (List.finRange p.n).foldl (fun (acc : Option (Fin p.n)) (k : Fin p.n) =>
        if k ≠ depot p ∧ k ∉ s.tree ∧ s.mind k < Option.elim acc ⊤ s.mind
        then some k else acc) none with
  | none =>
    obtain ⟨k0, hd, ht, hl⟩ := hex
    rw [hr] at hn
    exact absurd hl (hn rfl k0 (Finset.mem_univ _) hd ht)
  | some v =>
    rw [hr] at hs
    obtain ⟨hd, ht, hl, hmin⟩ := hs v rfl
    refine ⟨v, ?_, hd, ht, hl, fun k hkd hkt => hmin k (Finset.mem_univ _) hkd hkt⟩
    unfold primPick
    exact hr

private lemma prim_step (pi : Fin p.n → ℝ) (s : PrimState p) (A : Finset (Fin p.n))
    (hI : PInv pi s A) (hne : ∃ k ∈ offD p, k ∉ A) :
    ∃ v ∈ offD p, v ∉ A ∧ PInv pi (primStep p pi s) (insert v A) ∧
      ∃ μ : ℝ, (primStep p pi s).mst = s.mst + μ ∧
        ∀ y ∈ offD p, y ∉ A → ∀ z ∈ A, μ ≤ hw p pi z y := by
  obtain ⟨htree, hsub, hsec, hpar⟩ := hI
  obtain ⟨k0, hk0, hk0A⟩ := hne
  obtain ⟨j0, -, -, hm0, -⟩ := hpar k0 hk0 hk0A
  obtain ⟨v, hpick, hvd, hvt, hvlt, hvmin⟩ := pick_spec s
    ⟨k0, mem_offD.1 hk0, by rw [htree]; exact hk0A, by rw [hm0]; exact EReal.coe_lt_top _⟩
  rw [htree] at hvt hvmin
  have hvo : v ∈ offD p := mem_offD.2 hvd
  obtain ⟨jv, hjvA, hpv, hmv, hminv⟩ := hpar v hvo hvt
  refine ⟨v, hvo, hvt, ?_, hw p pi jv v, ?_, ?_⟩
  · simp only [primStep, hpick]
    refine ⟨by rw [htree], ?_, Finset.mem_insert_of_mem hsec, ?_⟩
    · exact Finset.insert_subset hvo hsub
    · intro k hk hkA
      have hkv : k ≠ v := fun e => hkA (e ▸ Finset.mem_insert_self _ _)
      have hkA' : k ∉ A := fun e => hkA (Finset.mem_insert_of_mem e)
      obtain ⟨j, hjA, hpj, hmj, hminj⟩ := hpar k hk hkA'
      have hnt : k ∉ insert v s.tree := by rw [htree]; exact hkA
      by_cases hc : ((hw p pi v k : ℝ) : EReal) < s.mind k
      · have hcond : k ≠ depot p ∧ k ∉ insert v s.tree ∧
            (((hkW p v k + pi v + pi k : ℝ)) : EReal) < s.mind k := ⟨mem_offD.1 hk, hnt, hc⟩
        refine ⟨v, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
        · dsimp only; rw [if_pos hcond]
        · dsimp only; rw [if_pos hcond]; rfl
        · intro j' hj'
          rcases Finset.mem_insert.1 hj' with rfl | hj'
          · exact le_rfl
          · rw [hmj] at hc
            exact (EReal.coe_lt_coe_iff.1 hc).le.trans (hminj j' hj')
      · have hcond : ¬ (k ≠ depot p ∧ k ∉ insert v s.tree ∧
            (((hkW p v k + pi v + pi k : ℝ)) : EReal) < s.mind k) := fun hh => hc hh.2.2
        refine ⟨j, Finset.mem_insert_of_mem hjA, ?_, ?_, ?_⟩
        · dsimp only; rw [if_neg hcond]; exact hpj
        · dsimp only; rw [if_neg hcond]; exact hmj
        · intro j' hj'
          rcases Finset.mem_insert.1 hj' with rfl | hj'
          · rw [hmj] at hc
            exact not_lt.1 (fun hh => hc (EReal.coe_lt_coe_iff.2 hh))
          · exact hminj j' hj'
  · simp only [primStep, hpick, hpv, hmv, EReal.toReal_coe]
  · intro y hy hyA z hz
    obtain ⟨jy, hjy, -, hmy, hminy⟩ := hpar y hy hyA
    have := hvmin y (mem_offD.1 hy) hyA
    rw [hmv, hmy] at this
    exact (EReal.coe_le_coe_iff.1 this).trans (hminy z hz)

/-- First step of Prim: the tree becomes `{hkSecond}`. -/
private noncomputable def prim0 (p : Params) : PrimState p :=
  ⟨∅, fun k => if k = hkSecond p then 0 else ⊤, fun _ => none, 0, fun _ => 0⟩

private lemma prim_init (pi : Fin p.n → ℝ) :
    PInv pi (primStep p pi (prim0 p)) {hkSecond p} ∧ (primStep p pi (prim0 p)).mst = 0 := by
  obtain ⟨v, hpick, hvd, hvt, hvlt, -⟩ := pick_spec (prim0 p)
    ⟨hkSecond p, sec_ne_dep, by simp [prim0], by simp [prim0]⟩
  have hv : v = hkSecond p := by
    by_contra hne
    simp [prim0, hne] at hvlt
  subst hv
  refine ⟨?_, ?_⟩
  · simp only [primStep, hpick]
    refine ⟨by simp [prim0], ?_, Finset.mem_singleton_self _, ?_⟩
    · simpa using mem_offD.2 sec_ne_dep
    · intro k hk hkA
      have hkv : k ≠ hkSecond p := by simpa using hkA
      have hcond : k ≠ depot p ∧ k ∉ insert (hkSecond p) (prim0 p).tree ∧
          (((hkW p (hkSecond p) k + pi (hkSecond p) + pi k : ℝ)) : EReal)
            < (prim0 p).mind k := by
        refine ⟨mem_offD.1 hk, by simpa [prim0] using hkv, ?_⟩
        simp [prim0, hkv]
        exact EReal.coe_lt_top _
      refine ⟨hkSecond p, Finset.mem_singleton_self _, ?_, ?_, ?_⟩
      · dsimp only; rw [if_pos hcond]
      · dsimp only; rw [if_pos hcond]; rfl
      · intro j' hj'
        rw [Finset.mem_singleton.1 hj']
  · simp only [primStep, hpick]
    simp [prim0]

/-- Edge of the forest: city `i ∈ J` is joined to `g i`. -/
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

private lemma exchange (pi : Fin p.n → ℝ) (g : Fin p.n → Fin p.n) (A J : Finset (Fin p.n))
    {v : Fin p.n} {μ : ℝ} (hJ : J ⊆ offD p) (hg : ∀ i ∈ J, g i ∈ offD p)
    (hvo : v ∈ offD p) (hvA : v ∉ A)
    (hμ : ∀ y ∈ offD p, y ∉ A → ∀ z ∈ A, μ ≤ hw p pi z y)
    (hreach : ∀ k ∈ offD p, ∃ a ∈ A, Relation.ReflTransGen (Redge g J) k a) :
    ∃ i0 ∈ J, μ ≤ hw p pi i0 (g i0) ∧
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
      · rw [← h2, ← h1, hw_comm]; exact this
      · rw [← h2, ← h1]; exact this
    · intro k hk
      obtain ⟨a, haA, hka⟩ := hreach k hk
      exact reroute g J A hy hz he hp hka haA

private lemma prim_bound (pi : Fin p.n → ℝ) (g : Fin p.n → Fin p.n) :
    ∀ (r : ℕ) (s : PrimState p) (A J : Finset (Fin p.n)), PInv pi s A →
      (offD p \ A).card = r → J.card ≤ r → J ⊆ offD p → (∀ i ∈ J, g i ∈ offD p) →
      (∀ k ∈ offD p, ∃ a ∈ A, Relation.ReflTransGen (Redge g J) k a) →
      ((primStep p pi)^[r] s).mst ≤ s.mst + ∑ i ∈ J, hw p pi i (g i) := by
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
    obtain ⟨v, hvo, hvA, hI', μ, hmst, hμ⟩ := prim_step pi s A hI hne
    obtain ⟨i0, hi0, hle, hreach'⟩ := exchange pi g A J hJ hg hvo hvA hμ hreach
    have hcard : (offD p \ insert v A).card = r := by
      have : offD p \ insert v A = (offD p \ A).erase v := by
        ext k
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      rw [this, Finset.card_erase_of_mem (by simp [hvo, hvA])]
      omega
    have := ih (primStep p pi s) (insert v A) (J.erase i0) hI' hcard
      (by rw [Finset.card_erase_of_mem hi0]; omega) ((Finset.erase_subset _ _).trans hJ)
      (fun i hi => hg i (Finset.mem_of_mem_erase hi)) hreach'
    rw [Function.iterate_succ_apply]
    have hs := Finset.add_sum_erase J (fun i => hw p pi i (g i)) hi0
    simp only at hs
    linarith

/-- Every city other than the depot is joined to the city after the depot by the tour arcs
that avoid the depot. -/
private lemma reach_tour {v : Vars p} (h : Feasible p v) :
    ∀ k ∈ offD p, Relation.ReflTransGen (Redge (nxt h) ((offD p).erase (prv h (depot p))))
      k (hkSecond p) := by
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
  have h2 := key _ (hkSecond p) (mem_offD.2 sec_ne_dep) rfl
  exact h1.trans (Relation.ReflTransGen.symmetric (Redge_symm _ _) h2)

private lemma hk_le {v : Vars p} (h : Feasible p v) (pi : Fin p.n → ℝ) :
    (hkOneTree p pi).1 - 2 * ∑ i, pi i ≤ obj p v := by
  have hn := p.hn
  have e1 : (hkOneTree p pi).1 = ((primStep p pi)^[p.n - 1] (prim0 p)).mst
      + (hkDepScan p pi).b1.toReal + (hkDepScan p pi).b2.toReal := rfl
  obtain ⟨hI1, hm1⟩ := prim_init pi
  have hpv : prv h (depot p) ∈ offD p := mem_offD.2 (prv_ne h _)
  set J := (offD p).erase (prv h (depot p)) with hJdef
  have hJc : J.card = p.n - 2 := by
    rw [hJdef, Finset.card_erase_of_mem hpv, card_offD]; omega
  have hsecA : (offD p \ {hkSecond p}).card = p.n - 2 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (mem_offD.2 sec_ne_dep),
      card_offD]
    omega
  have hiter : (primStep p pi)^[p.n - 1] (prim0 p) =
      (primStep p pi)^[p.n - 2] (primStep p pi (prim0 p)) := by
    have : p.n - 1 = (p.n - 2) + 1 := by omega
    rw [this, Function.iterate_succ_apply]
  have hg : ∀ i ∈ J, nxt h i ∈ offD p := by
    intro i hi
    rw [hJdef, Finset.mem_erase] at hi
    refine mem_offD.2 (fun e => hi.1 ?_)
    exact nxt_inj h (e.trans (nxt_prv h (depot p)).symm)
  have hmst := prim_bound pi (nxt h) (p.n - 2) (primStep p pi (prim0 p)) {hkSecond p} J hI1
    hsecA hJc.le (Finset.erase_subset _ _) hg
    (fun k hk => ⟨hkSecond p, Finset.mem_singleton_self _, reach_tour h k hk⟩)
  rw [hm1, ← hiter] at hmst
  have hdep := dep_scan pi (k1 := nxt h (depot p)) (k2 := prv h (depot p)) (nxt_ne h _)
    (prv_ne h _) (nxt_ne_prv h _)
  -- sum of the modified weights over all arcs of the tour
  have hs1 := Finset.add_sum_erase Finset.univ (fun i => hw p pi i (nxt h i))
    (Finset.mem_univ (depot p))
  have hs2 := Finset.add_sum_erase (offD p) (fun i => hw p pi i (nxt h i)) hpv
  have hoff : (Finset.univ.erase (depot p)) = offD p := rfl
  rw [hoff] at hs1
  have hsum : ∑ i, hw p pi i (nxt h i) = ∑ i, hkW p i (nxt h i) + 2 * ∑ i, pi i := by
    unfold hw
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Fintype.sum_bijective (nxt h) (nxt_bij h) (fun i => pi (nxt h i)) pi (fun _ => rfl)]
    ring
  have hle : ∑ i, hkW p i (nxt h i) ≤ obj p v := by
    rw [obj_eq h]
    exact Finset.sum_le_sum (fun i _ => min_le_left _ _)
  have hc : hw p pi (prv h (depot p)) (nxt h (prv h (depot p))) = hw p pi (depot p) (prv h (depot p)) := by
    rw [nxt_prv, hw_comm]
  simp only at hs1 hs2
  rw [hc] at hs2
  rw [e1]
  linarith

private lemma hkStep_best (ub : ℝ) (s : HKState p) :
    (hkStep p ub s).best = s.best ∨
    (hkStep p ub s).best = (((hkOneTree p s.pi).1 - 2 * ∑ i, s.pi i : ℝ) : EReal) := by
  unfold hkStep
  dsimp only
  split_ifs <;> simp

private lemma best_inv {v : Vars p} (h : Feasible p v) (ub : ℝ) :
    ∀ (t : ℕ) (s : HKState p), (s.best = ⊥ ∨ ∃ r : ℝ, s.best = (r : EReal) ∧ r ≤ obj p v) →
      (((hkStep p ub)^[t] s).best = ⊥ ∨
        ∃ r : ℝ, ((hkStep p ub)^[t] s).best = (r : EReal) ∧ r ≤ obj p v) := by
  intro t
  induction t with
  | zero => intro s hs; exact hs
  | succ t ih =>
    intro s hs
    have := ih s hs
    rw [Function.iterate_succ_apply']
    rcases hkStep_best ub ((hkStep p ub)^[t] s) with e | e
    · rw [e]; exact this
    · right
      exact ⟨_, e, hk_le h _⟩

private lemma hk_best {v : Vars p} (h : Feasible p v) :
    (hkBest p).toReal - 1 / 1000000 ≤ obj p v := by
  have hobj : 0 ≤ obj p v := by
    rw [obj_eq h]
    exact Finset.sum_nonneg (fun i _ => p.hc_nn _ _)
  have := best_inv h (hkUB p) 60 ⟨fun _ => 0, ⊥, 2, 0, False⟩ (Or.inl rfl)
  unfold hkBest
  rcases this with e | ⟨r, e, hr⟩
  · rw [e]; simp; linarith
  · rw [e]; simp; linarith

end HK

/-! ### The subtour rows on the nearest neighbours -/

section Neigh

variable {p : Params} {v : Vars p}

private lemma pair_le (h : Feasible p v) {i j : Fin p.n} (hij : i ≠ j) :
    v.x i j + v.x j i ≤ 1 := by
  have := dfj' h {i, j} ⟨i, by simp⟩ (by rw [Finset.card_pair hij]; have := p.hn; omega)
  simp only [Finset.sum_pair hij, h.hx_self, Finset.card_pair hij] at this
  push_cast at this
  omega

private lemma triple_le (h : Feasible p v) {i a b : Fin p.n} (hia : i ≠ a) (hib : i ≠ b)
    (hab : a ≠ b) :
    v.x i a + v.x i b + v.x a i + v.x a b + v.x b i + v.x b a ≤ 2 := by
  have hi : i ∉ ({a, b} : Finset (Fin p.n)) := by simp [hia, hib]
  have hc : ({i, a, b} : Finset (Fin p.n)).card = 3 := by
    rw [Finset.card_insert_of_notMem hi, Finset.card_pair hab]
  have := dfj' h {i, a, b} ⟨i, by simp⟩ (by rw [hc]; have := p.hn; omega)
  rw [hc] at this
  simp only [Finset.sum_insert hi, Finset.sum_pair hab, h.hx_self] at this
  push_cast at this
  omega

private lemma list_sum_eq {n : ℕ} (L : List (Fin n)) (hL : L.Nodup) (f : Fin n → Fin n → ℤ)
    (hf : ∀ a, f a a = 0) :
    (((L.product L).filter (fun pq => pq.1 ≠ pq.2)).map (fun pq => f pq.1 pq.2)).sum
      = ∑ a ∈ L.toFinset, ∑ b ∈ L.toFinset, f a b := by
  have hnd : ((L.product L).filter (fun pq => pq.1 ≠ pq.2)).Nodup :=
    (hL.product hL).filter _
  rw [← List.sum_toFinset _ hnd]
  have : ((L.product L).filter (fun pq => pq.1 ≠ pq.2)).toFinset
      = (L.toFinset ×ˢ L.toFinset).filter (fun pq => pq.1 ≠ pq.2) := by
    ext ⟨a, b⟩
    simp
  rw [this, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  by_cases hab : a = b
  · subst hab; simp [hf]
  · simp [hab]

private lemma five_le (h : Feasible p v) (L : List (Fin p.n)) (hL : L.Nodup) (hlen : L.length = 5)
    (hlt : 5 < p.n) :
    (((L.product L).filter (fun pq => pq.1 ≠ pq.2)).map (fun pq => v.x pq.1 pq.2)).sum ≤ 4 := by
  rw [list_sum_eq L hL v.x h.hx_self]
  have hc : L.toFinset.card = 5 := by rw [List.toFinset_card_of_nodup hL, hlen]
  have := dfj' h L.toFinset ⟨L.head (by rintro rfl; simp at hlen), by simp⟩ (by rw [hc]; exact hlt)
  rw [hc] at this
  push_cast at this
  omega

private lemma three_le (h : Feasible p v) (i : Fin p.n) (N : List (Fin p.n)) (hl : 3 ≤ N.length)
    (hnd : N.Nodup) (hne : ∀ j ∈ N, j ≠ i) :
    v.x i (N.getD 0 i) + v.x i (N.getD 1 i) + v.x (N.getD 0 i) i
      + v.x (N.getD 0 i) (N.getD 1 i) + v.x (N.getD 1 i) i + v.x (N.getD 1 i) (N.getD 0 i)
      ≤ 2 := by
  match N, hl, hnd, hne with
  | a :: b :: c :: rest, _, hnd, hne =>
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have hab : a ≠ b := by
      intro e; subst e; simp at hnd
    exact triple_le h (Ne.symm (hne a (by simp))) (Ne.symm (hne b (by simp))) hab

private lemma five_neigh (h : Feasible p v) (i : Fin p.n) (N : List (Fin p.n))
    (hl : N.length = 5) (hnd : N.Nodup) (hne : ∀ j ∈ N, j ≠ i) (hlt : 5 < p.n) :
    ((([i, N.getD 0 i, N.getD 1 i, N.getD 2 i, N.getD 3 i].product
        [i, N.getD 0 i, N.getD 1 i, N.getD 2 i, N.getD 3 i]).filter
        (fun pq => pq.1 ≠ pq.2)).map (fun pq => v.x pq.1 pq.2)).sum ≤ 4 := by
  match N, hl, hnd, hne with
  | [a0, a1, a2, a3, a4], _, hnd, hne =>
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine five_le h _ ?_ (by simp) hlt
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
    have h0 := hne a0 (by simp)
    have h1 := hne a1 (by simp)
    have h2 := hne a2 (by simp)
    have h3 := hne a3 (by simp)
    have h0' := Ne.symm h0
    have h1' := Ne.symm h1
    have h2' := Ne.symm h2
    have h3' := Ne.symm h3
    tauto

end Neigh

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have h : Feasible p v := h
  have hn := p.hn
  unfold Cut
  refine ⟨fun i hi => lk1 h i hi, hk_best h,
    fun i j hj => pair_le h (neigh_ne p i j hj).symm, fun h3 i => ?_, fun h5 i => ?_⟩
  · have hl : 3 ≤ (hkNeigh p i).length := by rw [neigh_len]; omega
    exact three_le h i _ hl (neigh_nodup p i) (neigh_ne p i)
  · have hl : (hkNeigh p i).length = 5 := by rw [neigh_len]; omega
    exact five_neigh h i _ hl (neigh_nodup p i) (neigh_ne p i) h5
