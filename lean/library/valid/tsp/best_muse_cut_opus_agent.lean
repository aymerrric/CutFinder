/- LIBRARY LABELS
name:       best_muse_cut_opus_agent
claim:      valid
problem:    tsp
python:     best_muse_cut_opus_agent.py   (the cut's Python code and idea, next to this file)
idea:       Crossover keeps the least-risky strong parts of each parent and drops the costly weak parts: pruned single-commodity flow with depot outflow n-1, balance inflow-outflow 1, zero return to depot, caps only off-depot with M2=n-2 and depot equality f[1,j]=(n-1)x[1,j] from Parent 1, third-cheapest conditional out/in lifts and assignment-star bound from Parent 1, full depot 2-cycle bans for all j from P...
families:   flow formulation; objective lower bound; 2-cycle elimination; depot position bounds
labels:     single-commodity flow formulation (depot-sourced flow with linking f <= (n-2) x); lifted outgoing-arc cost bounds from three cheapest successors; lifted incoming-arc cost bounds from three cheapest predecessors; depot 2-cycle elimination x_0j + x_j0 <= 1; MTZ position bounds at depot arcs; lifted MTZ 2-cycle elimination (Desrochers-Laporte) on nearest neighbours
techniques: sum of binaries equal to 1 has one nonzero term, so each city has a unique successor nxt and predecessor prv; successor map is injective hence bijective (a permutation of the cities); MTZ positions telescope: u increases by exactly 1 along every arc not entering the depot and the last city has u = n; a nonempty set closed under the successor contains all cities (max-u argument reaching the depot, then positions 1..n); DFJ: arcs inside a proper nonempty set S number at most |S|-1, since some city's successor leaves S; no 2-cycles: nxt(nxt i) != i, from closed-set cardinality 2 < n; row and column sums of cost times x collapse to the cost of the successor/predecessor; lifted bound from three cheapest sorted entries: the chosen arc cost is at least the linear lower bound using sortedness and nodup
summary:    The cut bundles a single-commodity flow with linking constraints, lifted lower bounds on the out/in arc cost of each city from its three cheapest neighbours, depot and nearest-neighbour 2-cycle, 3-cycle and 4-set subtour eliminations, and MTZ position bounds, together with a global bound built from star, 1-tree and 2-matching relaxations. The proof turns a feasible 0/1 assignment into successor/predecessor permutations, derives exact MTZ positions by telescoping, proves that closed sets cover all cities to get subtour and 2-cycle elimination, and handles the cost bounds by collapsing sums to t
lines:      1162 (proof part 1038)
prover:     opus agent   source: best_muse_cut_opus_agent   added: 2026-11-30
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma eq_zero_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
  lemma ex_one (h : Feasible p v) (i : Fin p.n) : ∃ j, v.x i j = 1
  lemma x_nxt (h : Feasible p v) (i : Fin p.n) : v.x i (nxt h i) = 1
  lemma x_eq (h : Feasible p v) (i j : Fin p.n)
  lemma xr_eq (h : Feasible p v) (i j : Fin p.n)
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
  lemma xr_eq' (h : Feasible p v) (i j : Fin p.n)
  lemma prv_ne (h : Feasible p v) (i : Fin p.n) : prv h i ≠ i
  lemma nxt_ne_prv (h : Feasible p v) (i : Fin p.n) : nxt h i ≠ prv h i
  lemma row_sum (h : Feasible p v) (i : Fin p.n) (g : Fin p.n → ℝ)
  lemma col_sum (h : Feasible p v) (i : Fin p.n) (g : Fin p.n → ℝ)
  lemma so_perm (p : Params) (k : Fin p.n → ℝ) (i : Fin p.n)
  lemma so_mem (p : Params) (k : Fin p.n → ℝ) (i j : Fin p.n)
  lemma so_nodup (p : Params) (k : Fin p.n → ℝ) (i : Fin p.n)
  lemma so_sorted (p : Params) (k : Fin p.n → ℝ) (i : Fin p.n)
  lemma so_length (p : Params) (k : Fin p.n → ℝ) (i : Fin p.n)
  lemma lift3 {α : Type} [DecidableEq α] (k : α → ℝ) (L : List α)
  lemma star2 {α : Type} [DecidableEq α] (k1 k2 : α → ℝ) (L1 L2 : List α)
  lemma two_le (l r : List ℝ) (x y : ℝ) (hp : l.Perm (x :: y :: r))
  abbrev Edge (p : Params) := ℝ × Fin p.n × Fin p.n
  abbrev St (p : Params) := (Fin p.n → Fin p.n) × ℝ × ℕ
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
  lemma mem_mstEdges (e : Edge p) : e ∈ mstEdges p ↔
  lemma mstEdges_nodup : (mstEdges p).Nodup
  lemma sw_nn (a b : Fin p.n) : 0 ≤ sw p a b := le_min (p.hc_nn a b) (p.hc_nn b a)
  lemma mst_le (h : Feasible p v)
  lemma obj_eq (h : Feasible p v) : obj p v = ∑ i, p.c i (nxt h i)
  lemma obj_eq' (h : Feasible p v) : obj p v = ∑ i, p.c (prv h i) i
  lemma obj_cut (h : Feasible p v)
  lemma two_obj (h : Feasible p v)
  lemma others_perm (i s q : Fin p.n) (hs : s ≠ i) (hq : q ≠ i) (hsq : s ≠ q)
  lemma star_le (h : Feasible p v) : 0.5 * ∑ i : Fin p.n, starBound p i ≤ obj p v
  lemma match_le (h : Feasible p v) : matchBound p ≤ obj p v
  lemma tree_le (h : Feasible p v) : treeBound p ≤ obj p v
  lemma global_le (h : Feasible p v) : globalBound p ≤ obj p v
  lemma dl1 (h : Feasible p v) {i j : Fin p.n} (hi : i ≠ depot p) (hj : j ≠ depot p)
  lemma tri (h : Feasible p v) {a b d : Fin p.n} (hab : a ≠ b) (had : a ≠ d)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The indices `j ≠ i` in increasing order, sorted by `(k j, j)` as Python's tuple sort / strict-`<` scans do. -/
noncomputable def sortedOthers (p : Params) (k : Fin p.n → ℝ) (i : Fin p.n) : List (Fin p.n) :=
  ((List.finRange p.n).filter (fun j => decide (j ≠ i))).mergeSort
    (fun a b => decide (k a < k b ∨ (k a = k b ∧ a ≤ b)))

/-- Successors of `i` by increasing `c i j` (entries 0,1,2 give `oj1`, `oj2` and `o1`, `o2`, `o3`). -/
noncomputable def outOrd (p : Params) (i : Fin p.n) : List (Fin p.n) :=
  sortedOthers p (fun j => p.c i j) i

/-- Predecessors of `i` by increasing `c j i` (entries 0,1,2 give `qj1`, `qj2` and `q1`, `q2`, `q3`). -/
noncomputable def inOrd (p : Params) (i : Fin p.n) : List (Fin p.n) :=
  sortedOthers p (fun j => p.c j i) i

/-- `near[i]`: the first three `j ≠ i` sorted by `(c i j + c j i, j)`. -/
noncomputable def near (p : Params) (i : Fin p.n) : List (Fin p.n) :=
  (sortedOthers p (fun j => p.c i j + p.c j i) i).take 3

/-- The value `bound` that city `i` adds to `tot`. -/
noncomputable def starBound (p : Params) (i : Fin p.n) : ℝ :=
  let oj1 := (outOrd p i).getD 0 i
  let oj2 := (outOrd p i).getD 1 i
  let qj1 := (inOrd p i).getD 0 i
  let qj2 := (inOrd p i).getD 1 i
  if oj1 ≠ qj1 then p.c i oj1 + p.c qj1 i
  else min (p.c i oj1 + p.c qj2 i) (p.c i oj2 + p.c qj1 i)

/-- Symmetric weight `min (c a b) (c b a)`. -/
noncomputable def sw (p : Params) (a b : Fin p.n) : ℝ := min (p.c a b) (p.c b a)

/-- Sum of the two smallest entries of a list of reals (multiset sense). -/
noncomputable def twoSmallest (l : List ℝ) : ℝ :=
  (l.mergeSort (fun a b => decide (a ≤ b))).getD 0 0 + (l.mergeSort (fun a b => decide (a ≤ b))).getD 1 0

/-- Off-depot edges `(w, a, b)` with `1 ≤ a < b` (Lean indices), generated in Python's order, stably sorted by weight. -/
noncomputable def mstEdges (p : Params) : List (ℝ × Fin p.n × Fin p.n) :=
  ((List.finRange p.n).flatMap (fun a => (List.finRange p.n).filterMap (fun b =>
      if 1 ≤ a.val ∧ a.val < b.val then some (sw p a b, a, b) else none))).mergeSort
    (fun e g => decide (e.1 ≤ g.1))

/-- One Kruskal step on the state (component label of each city, tree weight, edge count), stopping at `n - 2` edges. -/
noncomputable def kruskalStep (p : Params) (s : (Fin p.n → Fin p.n) × ℝ × ℕ)
    (e : ℝ × Fin p.n × Fin p.n) : (Fin p.n → Fin p.n) × ℝ × ℕ :=
  if s.2.2 < p.n - 2 ∧ s.1 e.2.1 ≠ s.1 e.2.2 then
    (fun w => if s.1 w = s.1 e.2.1 then s.1 e.2.2 else s.1 w, s.2.1 + e.1, s.2.2 + 1)
  else s

/-- `mst`: Kruskal's spanning-tree weight on the off-depot cities. -/
noncomputable def mstWeight (p : Params) : ℝ :=
  ((mstEdges p).foldl (kruskalStep p) (fun w => w, 0, 0)).2.1

/-- `bnd_tree = mst + w1 + w2` (two smallest symmetric depot weights). -/
noncomputable def treeBound (p : Params) : ℝ :=
  mstWeight p + twoSmallest (((List.finRange p.n).filter (fun j => decide (j ≠ depot p))).map
    (fun j => sw p (depot p) j))

/-- `bnd_match = 0.5 * twosum`. -/
noncomputable def matchBound (p : Params) : ℝ :=
  0.5 * ∑ i : Fin p.n, twoSmallest (((List.finRange p.n).filter (fun j => decide (j ≠ i))).map
    (fun j => sw p i j))

/-- `bnd`: the largest of the star, 1-tree and 2-matching bounds. -/
noncomputable def globalBound (p : Params) : ℝ :=
  max (max (0.5 * ∑ i : Fin p.n, starBound p i) (treeBound p)) (matchBound p)

/-- All constraints added by the cut (the `n ≥ 3` branch, as `4 ≤ p.n`), with the auxiliary flow `f`. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∃ f : Fin p.n → Fin p.n → ℝ,
    (∀ i j : Fin p.n, i ≠ j → 0 ≤ f i j ∧ f i j ≤ (p.n : ℝ) - 1) ∧
    (∀ k : Fin p.n, k ≠ depot p → f k (depot p) ≤ 0) ∧
    (∑ j ∈ univ.filter (fun j => j ≠ depot p), f (depot p) j = (p.n : ℝ) - 1) ∧
    (∀ k : Fin p.n, k ≠ depot p →
      ∑ i ∈ univ.filter (fun i => i ≠ k), f i k - ∑ j ∈ univ.filter (fun j => j ≠ k), f k j = 1) ∧
    (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i ≠ j →
      f i j ≤ ((p.n : ℝ) - 2) * (v.x i j : ℝ)) ∧
    (∀ j : Fin p.n, j ≠ depot p → f (depot p) j = ((p.n : ℝ) - 1) * (v.x (depot p) j : ℝ)) ∧
    (∀ i : Fin p.n,
      let L := outOrd p i
      let o1 := p.c i (L.getD 0 i)
      let o2 := p.c i (L.getD 1 i)
      let o3 := p.c i (L.getD 2 i)
      if 3 ≤ L.length then
        o3 - (o3 - o1) * (v.x i (L.getD 0 i) : ℝ) - (o3 - o2) * (v.x i (L.getD 1 i) : ℝ)
          ≤ ∑ j ∈ univ.filter (fun j => j ≠ i), p.c i j * (v.x i j : ℝ)
      else
        o2 - (o2 - o1) * (v.x i (L.getD 0 i) : ℝ)
          ≤ ∑ j ∈ univ.filter (fun j => j ≠ i), p.c i j * (v.x i j : ℝ)) ∧
    (∀ i : Fin p.n,
      let L := inOrd p i
      let q1 := p.c (L.getD 0 i) i
      let q2 := p.c (L.getD 1 i) i
      let q3 := p.c (L.getD 2 i) i
      if 3 ≤ L.length then
        q3 - (q3 - q1) * (v.x (L.getD 0 i) i : ℝ) - (q3 - q2) * (v.x (L.getD 1 i) i : ℝ)
          ≤ ∑ j ∈ univ.filter (fun j => j ≠ i), p.c j i * (v.x j i : ℝ)
      else
        q2 - (q2 - q1) * (v.x (L.getD 0 i) i : ℝ)
          ≤ ∑ j ∈ univ.filter (fun j => j ≠ i), p.c j i * (v.x j i : ℝ)) ∧
    (∀ j : Fin p.n, j ≠ depot p →
      v.u j + ((p.n : ℤ) - 2) * v.x (depot p) j ≤ (p.n : ℤ) ∧
      2 ≤ v.u j - ((p.n : ℤ) - 2) * v.x j (depot p)) ∧
    (∀ i : Fin p.n, i ≠ depot p → ∀ j ∈ near p i, j ≠ depot p → j ≠ i →
      (v.x i j : ℝ) ≤ f i j) ∧
    (∀ j : Fin p.n, j ≠ depot p → v.x (depot p) j + v.x j (depot p) ≤ 1) ∧
    (∀ i j : Fin p.n, j ∈ (near p i).take 2 → i ≠ j → i ≠ depot p → j ≠ depot p →
      v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j + ((p.n : ℤ) - 3) * v.x j i ≤ (p.n : ℤ) - 2 ∧
      v.u j - v.u i + ((p.n : ℤ) - 1) * v.x j i + ((p.n : ℤ) - 3) * v.x i j ≤ (p.n : ℤ) - 2) ∧
    (∀ i : Fin p.n, 2 ≤ (near p i).length →
      let b := (near p i).getD 0 i
      let d := (near p i).getD 1 i
      i ≠ b → i ≠ d → b ≠ d →
      v.x i b + v.x b i + v.x i d + v.x d i + v.x b d + v.x d b ≤ 2) ∧
    (4 < p.n → ∀ i : Fin p.n, i.val % 2 = 0 →
      let S : Finset (Fin p.n) := insert i (near p i).toFinset
      S.card = 4 →
      ∑ a ∈ S, ∑ b ∈ S.filter (fun b => b ≠ a), v.x a b ≤ 3) ∧
    (globalBound p ≤ ∑ i : Fin p.n, ∑ j ∈ univ.filter (fun j => j ≠ i), p.c i j * (v.x i j : ℝ))

/-! ### Tour structure: successor, exact positions, no short subtour -/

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

private lemma xr_eq (h : Feasible p v) (i j : Fin p.n) :
    (v.x i j : ℝ) = if j = nxt h i then 1 else 0 := by
  rw [x_eq h i j]; split_ifs <;> simp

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

private lemma xr_eq' (h : Feasible p v) (i j : Fin p.n) :
    (v.x j i : ℝ) = if j = prv h i then 1 else 0 := by
  rw [xr_eq h j i]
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

private lemma nxt_ne_prv (h : Feasible p v) (i : Fin p.n) : nxt h i ≠ prv h i := by
  intro e
  have := no2 h (prv h i)
  rw [nxt_prv, ← e] at this
  exact this rfl

/-- Row sum over `j ≠ i`. -/
private lemma row_sum (h : Feasible p v) (i : Fin p.n) (g : Fin p.n → ℝ) :
    ∑ j ∈ univ.filter (fun j => j ≠ i), g j * (v.x i j : ℝ) = g (nxt h i) := by
  simp_rw [xr_eq h i, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [nxt_ne h i]

private lemma col_sum (h : Feasible p v) (i : Fin p.n) (g : Fin p.n → ℝ) :
    ∑ j ∈ univ.filter (fun j => j ≠ i), g j * (v.x j i : ℝ) = g (prv h i) := by
  simp_rw [xr_eq' h i, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [prv_ne h i]

end Tour

/-! ### Sorted lists -/

section Lists

private lemma so_perm (p : Params) (k : Fin p.n → ℝ) (i : Fin p.n) :
    (sortedOthers p k i).Perm ((List.finRange p.n).filter (fun j => decide (j ≠ i))) :=
  List.mergeSort_perm _ _

private lemma so_mem (p : Params) (k : Fin p.n → ℝ) (i j : Fin p.n) :
    j ∈ sortedOthers p k i ↔ j ≠ i := by
  rw [(so_perm p k i).mem_iff]; simp

private lemma so_nodup (p : Params) (k : Fin p.n → ℝ) (i : Fin p.n) :
    (sortedOthers p k i).Nodup :=
  (so_perm p k i).nodup_iff.2 ((List.nodup_finRange _).filter _)

private lemma so_sorted (p : Params) (k : Fin p.n → ℝ) (i : Fin p.n) :
    (sortedOthers p k i).Pairwise (fun a b => k a ≤ k b) := by
  have := List.pairwise_mergeSort
    (le := fun a b => decide (k a < k b ∨ (k a = k b ∧ a ≤ b)))
    (by
      intro a b c hab hbc
      simp only [decide_eq_true_eq] at *
      rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
      · left; linarith
      · left; linarith
      · left; linarith
      · right; exact ⟨h1.trans h2, h1'.trans h2'⟩)
    (by
      intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases lt_trichotomy (k a) (k b) with h1 | h1 | h1
      · left; left; exact h1
      · rcases le_total a b with h2 | h2
        · left; right; exact ⟨h1, h2⟩
        · right; right; exact ⟨h1.symm, h2⟩
      · right; left; exact h1)
    ((List.finRange p.n).filter (fun j => decide (j ≠ i)))
  refine this.imp ?_
  intro a b hab
  simp only [decide_eq_true_eq] at hab
  rcases hab with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

private lemma so_length (p : Params) (k : Fin p.n → ℝ) (i : Fin p.n) :
    3 ≤ (sortedOthers p k i).length := by
  rw [(so_perm p k i).length_eq]
  have hnd := (List.nodup_finRange p.n).filter (fun j => decide (j ≠ i))
  rw [← List.toFinset_card_of_nodup hnd]
  have : ((List.finRange p.n).filter (fun j => decide (j ≠ i))).toFinset = univ.erase i := by
    ext j; simp
  rw [this, Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have := p.hn
  omega

/-- Lifted lower bound from the three cheapest entries of a sorted list. -/
private lemma lift3 {α : Type} [DecidableEq α] (k : α → ℝ) (L : List α)
    (hL : L.Pairwise (fun a b => k a ≤ k b)) (hnd : L.Nodup) (h3 : 3 ≤ L.length)
    (s d : α) (hs : s ∈ L) (X : α → ℝ) (hX : ∀ j, X j = if j = s then 1 else 0) :
    k (L.getD 2 d) - (k (L.getD 2 d) - k (L.getD 0 d)) * X (L.getD 0 d)
      - (k (L.getD 2 d) - k (L.getD 1 d)) * X (L.getD 1 d) ≤ k s := by
  match L, hL, hnd, h3, hs with
  | a :: b :: c :: rest, hL, hnd, _, hs =>
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hL
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    rw [hX a, hX b]
    by_cases hsa : s = a
    · subst hsa
      rw [if_pos rfl, if_neg (Ne.symm hnd.1.1)]; ring_nf; exact le_refl _
    · by_cases hsb : s = b
      · subst hsb
        rw [if_neg (fun e => hsa e.symm), if_pos rfl]; ring_nf; exact le_refl _
      · rw [if_neg (fun e => hsa e.symm), if_neg (fun e => hsb e.symm)]
        simp only [List.mem_cons] at hs
        rcases hs with e | e | e | e
        · exact absurd e hsa
        · exact absurd e hsb
        · subst e; simp
        · simpa using hL.2.2.1 s e

/-- The star bound of one city. -/
private lemma star2 {α : Type} [DecidableEq α] (k1 k2 : α → ℝ) (L1 L2 : List α)
    (h1 : L1.Pairwise (fun a b => k1 a ≤ k1 b)) (h2 : L2.Pairwise (fun a b => k2 a ≤ k2 b))
    (l1 : 3 ≤ L1.length) (l2 : 3 ≤ L2.length) (d s q : α) (hs : s ∈ L1) (hq : q ∈ L2)
    (hsq : s ≠ q) :
    (if L1.getD 0 d ≠ L2.getD 0 d then k1 (L1.getD 0 d) + k2 (L2.getD 0 d)
      else min (k1 (L1.getD 0 d) + k2 (L2.getD 1 d)) (k1 (L1.getD 1 d) + k2 (L2.getD 0 d)))
      ≤ k1 s + k2 q := by
  match L1, L2, h1, h2, l1, l2, hs, hq with
  | a1 :: b1 :: r1, a2 :: b2 :: r2, h1, h2, _, _, hs, hq =>
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    simp only [List.pairwise_cons, List.mem_cons] at h1 h2
    simp only [List.mem_cons] at hs hq
    have hs0 : k1 a1 ≤ k1 s := by
      rcases hs with e | e | e
      · rw [e]
      · rw [e]; exact h1.1 b1 (Or.inl rfl)
      · exact h1.1 s (Or.inr e)
    have hq0 : k2 a2 ≤ k2 q := by
      rcases hq with e | e | e
      · rw [e]
      · rw [e]; exact h2.1 b2 (Or.inl rfl)
      · exact h2.1 q (Or.inr e)
    split_ifs with hne
    · linarith
    · push_neg at hne
      by_cases hsa : s = a1
      · have hqa : q ≠ a2 := by rw [← hne, ← hsa]; exact Ne.symm hsq
        have hq1 : k2 b2 ≤ k2 q := by
          rcases hq with e | e | e
          · exact absurd e hqa
          · rw [e]
          · exact h2.2.1 q e
        rw [hsa]
        exact (min_le_left _ _).trans (by linarith)
      · have hs1 : k1 b1 ≤ k1 s := by
          rcases hs with e | e | e
          · exact absurd e hsa
          · rw [e]
          · exact h1.2.1 s e
        exact (min_le_right _ _).trans (by linarith)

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

end Lists

/-! ### Kruskal: its weight is at most that of the tour's path on the off-depot cities -/

section Kruskal

variable {p : Params}

private abbrev Edge (p : Params) := ℝ × Fin p.n × Fin p.n
private abbrev St (p : Params) := (Fin p.n → Fin p.n) × ℝ × ℕ

private lemma step_acc (s : St p) (e : Edge p) : ∃ a : ℕ, (a = 0 ∨ a = 1) ∧
    (kruskalStep p s e).2.1 = s.2.1 + a * e.1 ∧ (kruskalStep p s e).2.2 = s.2.2 + a := by
  unfold kruskalStep
  split_ifs
  · exact ⟨1, Or.inr rfl, by simp, rfl⟩
  · exact ⟨0, Or.inl rfl, by simp, rfl⟩

/-- Abel summation along the sorted edge list: an invariant `Good` that guarantees, at every
step, at least as many remaining `isP` edges as edges still to accept bounds the greedy weight
by the weight of the `isP` edges. -/
private lemma abel (isP : Edge p → Bool) (Good : St p → List (Edge p) → Prop)
    (hpres : ∀ s e R, Good s (e :: R) → Good (kruskalStep p s e) R)
    (hbound : ∀ s R, Good s R → (s.2.2 : ℝ) ≤ (p.n : ℝ) - 2 ∧
      (p.n : ℝ) - 2 - s.2.2 ≤ ((R.filter isP).length : ℝ)) :
    ∀ (R : List (Edge p)) (s : St p) (θ : ℝ), R.Pairwise (fun e g => e.1 ≤ g.1) →
      (∀ e ∈ R, θ ≤ e.1) → Good s R →
      (R.foldl (kruskalStep p) s).2.1 - s.2.1 ≤ ((R.filter isP).map (·.1)).sum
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
    have ih' := ih (kruskalStep p s e) e.1 (List.pairwise_cons.1 hsort).2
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

/-- The path edge `{i, nxt i}`, as it appears in `mstEdges`. -/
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

/-- Off-depot cities whose successor is not the depot: the tails of the path edges. -/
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

private lemma mem_mstEdges (e : Edge p) : e ∈ mstEdges p ↔
    1 ≤ e.2.1.val ∧ e.2.1.val < e.2.2.val ∧ e.1 = sw p e.2.1 e.2.2 := by
  unfold mstEdges
  rw [(List.mergeSort_perm _ _).mem_iff]
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
  constructor
  · rintro ⟨a, b, hb⟩
    split_ifs at hb with hc
    · simp only [Option.some.injEq] at hb
      subst hb
      exact ⟨hc.1, hc.2, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨e.2.1, e.2.2, ?_⟩
    rw [if_pos ⟨h1, h2⟩, ← h3]

private lemma mstEdges_nodup : (mstEdges p).Nodup := by
  unfold mstEdges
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

private lemma mst_le (h : Feasible p v) :
    mstWeight p ≤ ∑ i ∈ Pn h, sw p i (nxt h i) := by
  let Good : St p → List (Edge p) → Prop := fun s R =>
    (∀ e ∈ R, e ∈ mstEdges p) ∧ ((offD p).image s.1).card + s.2.2 = p.n - 1 ∧
    s.2.2 ≤ p.n - 2 ∧
    (∀ i ∈ Pn h, ed h i ∉ R → s.1 i = s.1 (nxt h i) ∨ p.n - 2 ≤ s.2.2)
  have hoff : (offD p).card = p.n - 1 := by
    unfold offD
    rw [Finset.filter_ne' univ (depot p), Finset.card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
  have edge_off : ∀ e ∈ mstEdges p, e.2.1 ∈ offD p ∧ e.2.2 ∈ offD p := by
    intro e he
    obtain ⟨h1, h2, _⟩ := (mem_mstEdges e).1 he
    exact ⟨mem_offD.2 (ne_depot.2 h1), mem_offD.2 (ne_depot.2 (by omega))⟩
  have hpres : ∀ s e R, Good s (e :: R) → Good (kruskalStep p s e) R := by
    rintro s e R ⟨hE, hC, hL, hG⟩
    obtain ⟨ha, hb⟩ := edge_off e (hE e List.mem_cons_self)
    refine ⟨fun g hg => hE g (List.mem_cons_of_mem _ hg), ?_, ?_, ?_⟩
    · unfold kruskalStep
      split_ifs with hc
      · have := merge_card s.1 e.2.1 e.2.2 ha hb hc.2
        simp only
        omega
      · exact hC
    · unfold kruskalStep
      split_ifs with hc
      · simp only; omega
      · exact hL
    · intro i hi hni
      by_cases hei : ed h i = e
      · have key : (kruskalStep p s e).1 e.2.1 = (kruskalStep p s e).1 e.2.2 ∨
            p.n - 2 ≤ (kruskalStep p s e).2.2 := by
          unfold kruskalStep
          split_ifs with hc
          · left; simp
          · push_neg at hc
            by_cases hcn : s.2.2 < p.n - 2
            · left; exact hc hcn
            · right; omega
        have c := ed_cases h i
        rw [hei] at c
        rcases c with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [a1, a2] at key
        · exact key
        · rcases key with k | k
          · left; exact k.symm
          · right; exact k
      · have hnot : ed h i ∉ e :: R := by
          simp only [List.mem_cons, not_or]; exact ⟨hei, hni⟩
        obtain ⟨a, _, _, hcnt⟩ := step_acc s e
        rcases hG i hi hnot with k | k
        · left
          unfold kruskalStep
          split_ifs
          · simp only [k]
          · exact k
        · right; rw [hcnt]; omega
  have hbound : ∀ s R, Good s R → (s.2.2 : ℝ) ≤ (p.n : ℝ) - 2 ∧
      (p.n : ℝ) - 2 - s.2.2 ≤ ((R.filter (isPe h)).length : ℝ) := by
    rintro s R ⟨hE, hC, hL, hG⟩
    have hn := p.hn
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
  have hsorted : (mstEdges p).Pairwise (fun e g => e.1 ≤ g.1) := by
    have := List.pairwise_mergeSort (le := fun e g : Edge p => decide (e.1 ≤ g.1))
      (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; linarith)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      ((List.finRange p.n).flatMap (fun a => (List.finRange p.n).filterMap (fun b =>
        if 1 ≤ a.val ∧ a.val < b.val then some (sw p a b, a, b) else none)))
    simpa using this
  have hinit : Good (fun w => w, 0, 0) (mstEdges p) := by
    refine ⟨fun e he => he, by simp [hoff], by simp, ?_⟩
    intro i hi hni
    exfalso
    apply hni
    unfold Pn at hi
    rw [Finset.mem_filter, mem_offD] at hi
    rw [mem_mstEdges]
    unfold ed
    split_ifs with hlt
    · exact ⟨ne_depot.1 hi.1, hlt, rfl⟩
    · have hne : (nxt h i).val ≠ i.val := fun e => nxt_ne h i (Fin.ext e)
      have hlt' : ¬ i.val < (nxt h i).val := hlt
      refine ⟨ne_depot.1 hi.2, ?_, rfl⟩
      show (nxt h i).val < i.val
      omega
  have habel := abel (isPe h) Good hpres hbound (mstEdges p) (fun w => w, 0, 0) 0 hsorted
    (fun e he => by rw [((mem_mstEdges e).1 he).2.2]; exact sw_nn _ _) hinit
  have h1 : mstWeight p ≤ (((mstEdges p).filter (isPe h)).map (·.1)).sum := by
    norm_num at habel
    unfold mstWeight
    exact habel
  refine h1.trans ?_
  rw [← List.sum_toFinset _ (mstEdges_nodup.filter _)]
  have hsub : ((mstEdges p).filter (isPe h)).toFinset ⊆ (Pn h).image (ed h) := by
    rintro ⟨w, a, b⟩ he
    rw [List.mem_toFinset, List.mem_filter] at he
    obtain ⟨hm, hP⟩ := he
    obtain ⟨h1, h2, h3⟩ := (mem_mstEdges _).1 hm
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
  calc ∑ e ∈ ((mstEdges p).filter (isPe h)).toFinset, e.1
      ≤ ∑ e ∈ (Pn h).image (ed h), e.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e he _ => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
          rw [ed_fst]; exact sw_nn _ _)
    _ = ∑ i ∈ Pn h, (ed h i).1 := Finset.sum_image (fun a _ b _ e => ed_inj h e)
    _ = ∑ i ∈ Pn h, sw p i (nxt h i) := Finset.sum_congr rfl (fun i _ => ed_fst h i)

end Kruskal

/-! ### The global bound -/

section Global

variable {p : Params} {v : Vars p}

private lemma obj_eq (h : Feasible p v) : obj p v = ∑ i, p.c i (nxt h i) := by
  unfold obj
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp_rw [xr_eq h i, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

private lemma obj_eq' (h : Feasible p v) : obj p v = ∑ i, p.c (prv h i) i := by
  rw [obj_eq h]
  refine Fintype.sum_bijective (nxt h) (nxt_bij h) _ _ (fun i => ?_)
  have : prv h (nxt h i) = i := nxt_inj h (nxt_prv h _)
  rw [this]

private lemma obj_cut (h : Feasible p v) :
    ∑ i : Fin p.n, ∑ j ∈ univ.filter (fun j => j ≠ i), p.c i j * (v.x i j : ℝ) = obj p v := by
  rw [obj_eq h]
  exact Finset.sum_congr rfl (fun i _ => row_sum h i (p.c i))

private lemma two_obj (h : Feasible p v) :
    ∑ i, (p.c i (nxt h i) + p.c (prv h i) i) = 2 * obj p v := by
  rw [Finset.sum_add_distrib, ← obj_eq h, ← obj_eq' h]; ring

private lemma others_perm (i s q : Fin p.n) (hs : s ≠ i) (hq : q ≠ i) (hsq : s ≠ q) :
    ∃ r, ((List.finRange p.n).filter (fun j => decide (j ≠ i))).Perm (s :: q :: r) := by
  set l := (List.finRange p.n).filter (fun j => decide (j ≠ i))
  have hs' : s ∈ l := by simp [l, hs]
  have hq' : q ∈ l.erase s := (List.mem_erase_of_ne (Ne.symm hsq)).2 (by simp [l, hq])
  exact ⟨(l.erase s).erase q,
    (List.perm_cons_erase hs').trans (List.Perm.cons _ (List.perm_cons_erase hq'))⟩

private lemma star_le (h : Feasible p v) : 0.5 * ∑ i : Fin p.n, starBound p i ≤ obj p v := by
  have : ∑ i, starBound p i ≤ ∑ i, (p.c i (nxt h i) + p.c (prv h i) i) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    unfold starBound
    exact star2 (p.c i) (fun j => p.c j i) (outOrd p i) (inOrd p i) (so_sorted p _ i)
      (so_sorted p _ i) (so_length p _ i) (so_length p _ i) i (nxt h i) (prv h i)
      ((so_mem p _ i _).2 (nxt_ne h i)) ((so_mem p _ i _).2 (prv_ne h i)) (nxt_ne_prv h i)
  rw [two_obj h] at this
  linarith

private lemma match_le (h : Feasible p v) : matchBound p ≤ obj p v := by
  unfold matchBound
  have : ∑ i : Fin p.n, twoSmallest (((List.finRange p.n).filter (fun j => decide (j ≠ i))).map
      (fun j => sw p i j)) ≤ ∑ i, (p.c i (nxt h i) + p.c (prv h i) i) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    obtain ⟨r, hr⟩ := others_perm i (nxt h i) (prv h i) (nxt_ne h i) (prv_ne h i)
      (nxt_ne_prv h i)
    have := two_le _ _ _ _ (hr.map (fun j => sw p i j))
    have h1 : sw p i (nxt h i) ≤ p.c i (nxt h i) := min_le_left _ _
    have h2 : sw p i (prv h i) ≤ p.c (prv h i) i := min_le_right _ _
    linarith
  rw [two_obj h] at this
  linarith

private lemma tree_le (h : Feasible p v) : treeBound p ≤ obj p v := by
  unfold treeBound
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
  linarith

private lemma global_le (h : Feasible p v) : globalBound p ≤ obj p v :=
  max_le (max_le (star_le h) (tree_le h)) (match_le h)

end Global

/-! ### The local families -/

section Local

variable {p : Params} {v : Vars p}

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

private lemma tri (h : Feasible p v) {a b d : Fin p.n} (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) : v.x a b + v.x b a + v.x a d + v.x d a + v.x b d + v.x d b ≤ 2 := by
  have hc : ({a, b, d} : Finset (Fin p.n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, had]),
      Finset.card_pair hbd]
  have := dfj h {a, b, d} ⟨a, by simp⟩ (by rw [hc]; have := p.hn; omega)
  rw [hc] at this
  simp [Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton, hab, had, hbd,
    Ne.symm hab, Ne.symm had, Ne.symm hbd] at this
  linarith

end Local

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hn := p.hn
  have hu2 : ∀ i, i ≠ depot p → (2 : ℝ) ≤ (v.u i : ℝ) := fun i hi => by
    exact_mod_cast h.hu_lo i hi
  have hun : ∀ i, i ≠ depot p → (v.u i : ℝ) ≤ (p.n : ℝ) := fun i hi => by
    exact_mod_cast h.hu_hi i hi
  have hx01 : ∀ i j, (v.x i j : ℝ) = 0 ∨ (v.x i j : ℝ) = 1 := fun i j => by
    rcases h.hx_bin i j with e | e <;> simp [e]
  have hnr : (4 : ℝ) ≤ p.n := by exact_mod_cast hn
  have huD : (v.u (depot p) : ℝ) = 1 := by rw [h.hu_depot]; simp
  -- position facts, as reals
  have hnx : ∀ i, nxt h i ≠ depot p → (v.u (nxt h i) : ℝ) = v.u i + 1 := fun i hi => by
    rw [u_nxt h hi]; push_cast; ring
  have hlast : ∀ i, nxt h i = depot p → (v.u i : ℝ) = p.n := fun i hi => by
    rw [u_last h hi]; simp
  refine ⟨fun i j => if i = depot p then ((p.n : ℝ) - 1) * (v.x (depot p) j : ℝ)
    else if j = depot p then 0 else ((p.n : ℝ) - (v.u i : ℝ)) * (v.x i j : ℝ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- bounds of the flow
    intro i j _
    dsimp only
    by_cases hi : i = depot p
    · simp only [if_pos hi]
      rcases hx01 (depot p) j with e | e <;> rw [e] <;> constructor <;> linarith
    · simp only [if_neg hi]
      split_ifs
      · constructor <;> linarith
      · have := hu2 i hi; have := hun i hi
        rcases hx01 i j with e | e <;> rw [e] <;> constructor <;> linarith
  · intro k hk
    dsimp only
    rw [if_neg hk, if_pos rfl]
  · dsimp only
    simp only [if_pos rfl]
    exact row_sum h (depot p) (fun _ => (p.n : ℝ) - 1)
  · -- balance
    intro k hk
    dsimp only
    have hin : ∑ i ∈ univ.filter (fun i => i ≠ k),
        (if i = depot p then ((p.n : ℝ) - 1) * (v.x (depot p) k : ℝ)
        else if k = depot p then 0 else ((p.n : ℝ) - (v.u i : ℝ)) * (v.x i k : ℝ)) =
        (fun i => if i = depot p then (p.n : ℝ) - 1 else (p.n : ℝ) - v.u i) (prv h k) := by
      refine (Finset.sum_congr rfl (fun i _ => ?_)).trans
        (col_sum h k (fun i => if i = depot p then (p.n : ℝ) - 1 else (p.n : ℝ) - v.u i))
      beta_reduce
      by_cases hi : i = depot p
      · rw [if_pos hi, if_pos hi, hi]
      · rw [if_neg hi, if_neg hk, if_neg hi]
    have hout : ∑ j ∈ univ.filter (fun j => j ≠ k),
        (if k = depot p then ((p.n : ℝ) - 1) * (v.x (depot p) j : ℝ)
        else if j = depot p then 0 else ((p.n : ℝ) - (v.u k : ℝ)) * (v.x k j : ℝ)) =
        (fun j => if j = depot p then (0 : ℝ) else (p.n : ℝ) - v.u k) (nxt h k) := by
      refine (Finset.sum_congr rfl (fun j _ => ?_)).trans
        (row_sum h k (fun j => if j = depot p then (0 : ℝ) else (p.n : ℝ) - v.u k))
      beta_reduce
      rw [if_neg hk]
      by_cases hj : j = depot p
      · rw [if_pos hj, if_pos hj, zero_mul]
      · rw [if_neg hj, if_neg hj]
    rw [hin, hout]
    simp only
    have hpk := nxt_prv h k
    by_cases hp : prv h k = depot p
    · rw [if_pos hp]
      have : (v.u k : ℝ) = 2 := by
        have := hnx (prv h k) (by rw [hpk]; exact hk)
        rw [hpk, hp, huD] at this; linarith
      by_cases hq : nxt h k = depot p
      · have := hlast k hq; linarith
      · rw [if_neg hq]; linarith
    · rw [if_neg hp]
      have := hnx (prv h k) (by rw [hpk]; exact hk)
      rw [hpk] at this
      by_cases hq : nxt h k = depot p
      · rw [if_pos hq]; have := hlast k hq; linarith
      · rw [if_neg hq]; linarith
  · -- capacities off the depot
    intro i j hi hj _
    dsimp only
    rw [if_neg hi, if_neg hj]
    have := hu2 i hi
    rcases hx01 i j with e | e <;> rw [e] <;> linarith
  · intro j _
    dsimp only
    rw [if_pos rfl]
  · -- lifted out-cost
    intro i
    dsimp only
    have hl : 3 ≤ (outOrd p i).length := so_length p _ i
    rw [if_pos hl, show (∑ j ∈ univ.filter (fun j => j ≠ i), p.c i j * (v.x i j : ℝ)) =
      p.c i (nxt h i) from row_sum h i (p.c i)]
    exact lift3 (p.c i) (outOrd p i) (so_sorted p _ i) (so_nodup p _ i) hl (nxt h i) i
      ((so_mem p _ i _).2 (nxt_ne h i)) (fun j => (v.x i j : ℝ)) (xr_eq h i)
  · -- lifted in-cost
    intro i
    dsimp only
    have hl : 3 ≤ (inOrd p i).length := so_length p _ i
    rw [if_pos hl, show (∑ j ∈ univ.filter (fun j => j ≠ i), p.c j i * (v.x j i : ℝ)) =
      p.c (prv h i) i from col_sum h i (fun j => p.c j i)]
    exact lift3 (fun j => p.c j i) (inOrd p i) (so_sorted p _ i) (so_nodup p _ i) hl
      (prv h i) i ((so_mem p _ i _).2 (prv_ne h i)) (fun j => (v.x j i : ℝ)) (xr_eq' h i)
  · -- depot bans
    intro j hj
    have a1 := h.hu_lo j hj
    have a2 := h.hu_hi j hj
    rw [x_eq h (depot p) j, x_eq h j (depot p)]
    constructor
    · split_ifs with e
      · have := u_nxt h (show nxt h (depot p) ≠ depot p by rw [← e]; exact hj)
        rw [← e, h.hu_depot] at this; omega
      · omega
    · split_ifs with e
      · have := u_last h e.symm; omega
      · omega
  · -- the flow carries at least the arc on near arcs
    intro i hi j _ hj hji
    dsimp only
    rw [if_neg hi, if_neg hj]
    rw [xr_eq h i j]
    split_ifs with e
    · have := hnx i (by rw [← e]; exact hj)
      rw [← e] at this
      have := hun j hj
      linarith
    · simp
  · -- depot 2-cycles
    intro j _
    rw [x_eq h (depot p) j, x_eq h j (depot p)]
    split_ifs with e1 e2
    · exfalso; exact no2 h (depot p) (by rw [← e1, ← e2])
    all_goals omega
  · -- Desrochers-Laporte pairs
    intro i j _ hij hi hj
    exact ⟨dl1 h hi hj, dl1 h hj hi⟩
  · -- triples
    intro i _
    dsimp only
    intro hb hd hbd
    exact tri h hb hd hbd
  · -- quadruples
    intro _ i _
    dsimp only
    intro hcard
    have := dfj h (insert i (near p i).toFinset) ⟨i, mem_insert_self _ _⟩ (by omega)
    rw [hcard] at this
    push_cast at this
    linarith
  · rw [obj_cut h]
    exact global_le h
