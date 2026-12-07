/- LIBRARY LABELS
name:       tsp_sonnet_faisan_20261122_115433_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_sonnet_faisan_20261122_115433_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       I start from Parent 2, the better scorer, and keep its subtour, Desrochers–Laporte (DL) and depot rows, as well as its lifted lower row u[i] >= 3 - x[1,i] + (n-3)*x[i,1]. The only difference between the parents is the upper depot row on u. I use Parent 1's tighter row u[i] <= n-1 + x[i,1] - (n-3)*x[1,i] for the cities closest to the depot, where depot arcs are most likely to be fractional and the ...
families:   2-cycle elimination; subtour on node sets; subtour on 3 nodes; lifted MTZ; depot position bounds
labels:     2-cycle elimination; subtour elimination on small node sets (greedy-selected 3-, 4-, 5-subsets); subtour elimination on nearest-neighbour triples; Desrochers–Laporte lifted MTZ constraints; lifted MTZ bounds on depot-adjacent u (Desrochers–Laporte depot rows); depot triangle subtour elimination on nearest-to-depot pairs
techniques: MTZ gap x_ij*(u_j-u_i-1) plus n*x_i,depot is nonnegative and sums to zero, so every used arc raises u by exactly 1; arc into a non-depot city raises u by exactly 1; arc out of the depot gives u=2 and arc into the depot gives u=n; a city not right after the depot has u>=3 and one not right before it has u<=n-1; sum of binaries equal to 1 has one nonzero term; in-degree and out-degree equal to 1 bound the arc sum over a node set by |T|-1 once one node has no outgoing arc inside T; node set without depot: the city with maximal u has no arc inside the set; node set with depot and fewer than n nodes: if every node sends its arc inside the set, induction on u shows the set is all cities, a contradiction
summary:    The cut bundles 2-cycle inequalities, subtour elimination inequalities on greedy, nearest-neighbour and depot-adjacent small node sets, and Desrochers–Laporte lifted MTZ rows and u-bounds around the depot. The proof first derives from feasibility that the MTZ slack vanishes, so each used arc increases u by exactly 1 (with the depot at u=1 and its predecessor at u=n); the rows then follow by case splits on the binary arcs with omega, and the subtour bounds by degree counting plus a max-u or reachability argument.
lines:      581 (proof part 504)
prover:     sonnet agent   source: tsp_sonnet_faisan_20261122_115433_sonnet_agent   added: 2026-12-06
lemmas:
  def cities2 (p : Params) : List (Fin p.n)
  def arcSum (p : Params) (v : Vars p) (T : List (Fin p.n)) : ℤ
  def Cut (p : Params) (v : Vars p) : Prop
  lemma pair_le {n : ℕ} {f : Fin n → ℤ} (hnn : ∀ k, 0 ≤ f k) {a b : Fin n}
  lemma exists_one_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
  def gap (p : Params) (v : Vars p) (i j : Fin p.n) : ℤ
  lemma gap_nonneg {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma gap_sum {p : Params} {v : Vars p} (h : Feasible p v)
  lemma gap_zero {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma after_depot {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma before_depot {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma step {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma low {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma up {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma x_nn {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n) : 0 ≤ v.x i j
  lemma ne_depot_of_lt {p : Params} {i j : Fin p.n} (hij : i < j) : j ≠ depot p
  lemma two_cycle {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma dl_row {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma low_row {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma up_row {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma loose_row {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma arcSum_eq {p : Params} {v : Vars p} (h : Feasible p v) (T : List (Fin p.n))
  lemma out_le {p : Params} {v : Vars p} (h : Feasible p v) (T : Finset (Fin p.n))
  lemma sum_le_card {p : Params} {v : Vars p} (h : Feasible p v) (T : Finset (Fin p.n))
  lemma nodepot_bound {p : Params} {v : Vars p} (h : Feasible p v) (T : Finset (Fin p.n))
  lemma depot_bound {p : Params} {v : Vars p} (h : Feasible p v) (T : Finset (Fin p.n))
  lemma mem_cities2 (p : Params) (x : Fin p.n) : x ∈ cities2 p ↔ x ≠ depot p
  lemma nearList_ne (p : Params) (i x : Fin p.n) (hx : x ∈ nearList p i)
  lemma dnList_ne (p : Params) (x : Fin p.n) (hx : x ∈ dnList p) : x ≠ depot p
  lemma foldl_mem {α : Type} (g : Option α → α → Option α)
  lemma pickMin_mem {α : Type} (f : α → ℝ) (l : List α) (b : α)
  lemma greedyStep_inv (p : Params) (P : Fin p.n → Prop)
  lemma greedyRun_inv (p : Params) (P : Fin p.n → Prop) (S cand : List (Fin p.n))
  lemma greedyStep_mono (p : Params) (st : List (Fin p.n) × List (Fin p.n)) (x : Fin p.n)
  lemma greedyRun_depot (p : Params) (S cand : List (Fin p.n)) (hS : depot p ∈ S)
  lemma arcSum_tri {p : Params} {v : Vars p} (h : Feasible p v) {a b : Fin p.n}
  lemma arcSum_dup {p : Params} {v : Vars p} (h : Feasible p v) (a : Fin p.n)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Cities 2..n, as indices in increasing order (every index except the depot). -/
def cities2 (p : Params) : List (Fin p.n) :=
  (List.finRange p.n).filter (fun i => decide (i ≠ depot p))

open Classical in
/-- First minimiser of `f` in a list (Python `min` with key; ties go to the first element). -/
noncomputable def pickMin {α : Type} (f : α → ℝ) (l : List α) : Option α :=
  l.foldl (fun acc j => match acc with
    | none => some j
    | some b => if f j < f b then some j else some b) none

open Classical in
/-- One greedy step: append to `S` the candidate with least total cost `c[j,q]` over `q ∈ S`, remove it from `cand`. -/
noncomputable def greedyStep (p : Params) (st : List (Fin p.n) × List (Fin p.n)) :
    List (Fin p.n) × List (Fin p.n) :=
  match pickMin (fun j => (st.1.map (fun q => p.c j q)).sum) st.2 with
  | none => st
  | some b => (st.1 ++ [b], st.2.erase b)

/-- The greedy state after `k` steps starting from `S` and `cand`. -/
noncomputable def greedyRun (p : Params) (S cand : List (Fin p.n)) (k : ℕ) :
    List (Fin p.n) × List (Fin p.n) :=
  (greedyStep p)^[k] (S, cand)

open Classical in
/-- Cities 2..n other than `i`, stably sorted by `c[i,j]`. -/
noncomputable def nearList (p : Params) (i : Fin p.n) : List (Fin p.n) :=
  ((cities2 p).filter (fun j => decide (j ≠ i))).mergeSort
    (fun a b => decide (p.c i a ≤ p.c i b))

open Classical in
/-- The 4 cities 2..n with smallest `c[1,j]` (stable sort). -/
noncomputable def dnList (p : Params) : List (Fin p.n) :=
  ((cities2 p).mergeSort (fun a b => decide (p.c (depot p) a ≤ p.c (depot p) b))).take 4

open Classical in
/-- The set of cities closest to the depot by `c[1,j] + c[j,1]`, of size `max 4 (n/5)`. -/
noncomputable def closeList (p : Params) : List (Fin p.n) :=
  ((cities2 p).mergeSort
    (fun a b => decide (p.c (depot p) a + p.c a (depot p) ≤ p.c (depot p) b + p.c b (depot p)))).take
    (max 4 (p.n / 5))

/-- Sum of `x[a,b]` over ordered pairs `a ≠ b` of distinct members of `T`. -/
def arcSum (p : Params) (v : Vars p) (T : List (Fin p.n)) : ℤ :=
  ∑ a ∈ T.toFinset, ∑ b ∈ T.toFinset, if a ≠ b then v.x a b else 0

/-- The cut: two-cycle, greedy subtour, Desrochers–Laporte, depot-u rows, depot triangles and the 4-set row. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (6 ≤ p.n →
    (∀ i : Fin p.n, i ≠ depot p →
      (∀ m : ℕ, (m = 3 ∨ m = 4 ∨ m = 5) →
        ((greedyRun p [i] ((cities2 p).filter (fun j => decide (j ≠ i))) (m - 1)).1.length = m →
          arcSum p v (greedyRun p [i] ((cities2 p).filter (fun j => decide (j ≠ i))) (m - 1)).1
            ≤ (m : ℤ) - 1)) ∧
      arcSum p v (i :: (nearList p i).take 2) ≤ ((i :: (nearList p i).take 2).length : ℤ) - 1) ∧
    (∀ i : Fin p.n, i ≠ depot p → ∀ j ∈ (nearList p i).take 4,
      (v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j + ((p.n : ℤ) - 3) * v.x j i ≤ (p.n : ℤ) - 2) ∧
      (v.u j - v.u i + ((p.n : ℤ) - 1) * v.x j i + ((p.n : ℤ) - 3) * v.x i j ≤ (p.n : ℤ) - 2)) ∧
    (∀ i : Fin p.n, i ≠ depot p →
      (if i ∈ closeList p then
        v.u i ≤ (p.n : ℤ) - 1 + v.x i (depot p) - ((p.n : ℤ) - 3) * v.x (depot p) i
      else
        v.u i ≤ (p.n : ℤ) - ((p.n : ℤ) - 2) * v.x (depot p) i) ∧
      v.u i ≥ 3 - v.x (depot p) i + ((p.n : ℤ) - 3) * v.x i (depot p)) ∧
    (∀ a b : Fin p.n, List.Sublist [a, b] (dnList p) →
      arcSum p v [depot p, a, b] ≤ 2) ∧
    ((greedyRun p [depot p] (cities2 p) 3).1.length = 4 → 4 ≤ p.n - 1 →
      arcSum p v (greedyRun p [depot p] (cities2 p) 3).1 ≤ 3))

/-- In a nonnegative family, two distinct entries sum to at most the total. -/
private lemma pair_le {n : ℕ} {f : Fin n → ℤ} (hnn : ∀ k, 0 ≤ f k) {a b : Fin n}
    (hab : a ≠ b) : f a + f b ≤ ∑ k, f k := by
  have hle : ∑ k ∈ ({a, b} : Finset (Fin n)), f k ≤ ∑ k, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hnn k)
  rwa [Finset.sum_pair hab] at hle

/-- In a 0/1 family that sums to 1, some entry is 1. -/
private lemma exists_one_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
    (hsum : ∑ k, f k = 1) : ∃ k, f k = 1 := by
  by_contra hne
  push_neg at hne
  have hzero : ∑ k, f k = 0 := Finset.sum_eq_zero (fun k _ => (hbin k).resolve_right (hne k))
  omega

/-- The slack of arc `(i, j)`, shifted by `n` on the arcs that enter the depot. -/
private def gap (p : Params) (v : Vars p) (i j : Fin p.n) : ℤ :=
  v.x i j * (v.u j - v.u i - 1) + (if j = depot p then (p.n : ℤ) * v.x i j else 0)

private lemma gap_nonneg {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n) :
    0 ≤ gap p v i j := by
  unfold gap
  by_cases hij : i = j
  · subst hij
    rw [h.hx_self]
    simp
  by_cases hj : j = depot p
  · subst hj
    have := h.hu_hi i hij
    rw [if_pos rfl, h.hu_depot]
    rcases h.hx_bin i (depot p) with a | a <;> rw [a] <;> omega
  · rw [if_neg hj]
    by_cases hi : i = depot p
    · subst hi
      have := h.hu_lo j hj
      rw [h.hu_depot]
      rcases h.hx_bin (depot p) j with a | a <;> rw [a] <;> omega
    · have := h.hmtz i j hi hj hij
      rcases h.hx_bin i j with a | a <;> rw [a] at this ⊢ <;> omega

private lemma gap_sum {p : Params} {v : Vars p} (h : Feasible p v) :
    ∑ i, ∑ j, gap p v i j = 0 := by
  have hrow : ∀ i, ∑ j, gap p v i j =
      (∑ j, v.x i j * v.u j) - v.u i - 1 + (p.n : ℤ) * v.x i (depot p) := by
    intro i
    have e1 : ∑ j, gap p v i j = ∑ j, v.x i j * v.u j - v.u i * ∑ j, v.x i j
        - ∑ j, v.x i j + ∑ j, (if j = depot p then (p.n : ℤ) * v.x i j else 0) := by
      simp only [gap, sum_add_distrib, mul_sum, ← sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro j _
      ring
    rw [e1, h.hout i, Finset.sum_ite_eq']
    simp
  rw [sum_congr rfl (fun i _ => hrow i)]
  have hswap : ∑ i, ∑ j, v.x i j * v.u j = ∑ j, v.u j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul, h.hin j, one_mul]
  have hd : ∑ i, (p.n : ℤ) * v.x i (depot p) = p.n := by rw [← mul_sum, h.hin, mul_one]
  simp only [sum_add_distrib, sum_sub_distrib, hswap, hd, sum_const, card_univ,
    Fintype.card_fin]
  simp

private lemma gap_zero {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n) :
    gap p v i j = 0 := by
  have h0 := gap_sum h
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => gap_nonneg h i j))] at h0
  have h1 := h0 i (mem_univ _)
  rw [sum_eq_zero_iff_of_nonneg (fun j _ => gap_nonneg h i j)] at h1
  exact h1 j (mem_univ _)

/-- Right after the depot: `u = 2`. -/
private lemma after_depot {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
    (hi : i ≠ depot p) : v.x (depot p) i = 0 ∨ v.u i = 2 := by
  rcases h.hx_bin (depot p) i with a | a
  · exact Or.inl a
  · right
    have := gap_zero h (depot p) i
    unfold gap at this
    rw [if_neg hi, a, h.hu_depot] at this
    omega

/-- Right before the depot: `u = n`. -/
private lemma before_depot {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
    (_hi : i ≠ depot p) : v.x i (depot p) = 0 ∨ v.u i = p.n := by
  rcases h.hx_bin i (depot p) with a | a
  · exact Or.inl a
  · right
    have := gap_zero h i (depot p)
    unfold gap at this
    rw [if_pos rfl, a, h.hu_depot] at this
    omega

/-- An arc into a city other than the depot raises `u` by exactly 1. -/
private lemma step {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
    (hj : j ≠ depot p) : v.x i j = 0 ∨ v.u j = v.u i + 1 := by
  rcases h.hx_bin i j with a | a
  · exact Or.inl a
  · right
    have := gap_zero h i j
    unfold gap at this
    rw [if_neg hj, a] at this
    omega

/-- A city not right after the depot has `u ≥ 3`. -/
private lemma low {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
    (hi : i ≠ depot p) : v.x (depot p) i = 1 ∨ 3 ≤ v.u i := by
  obtain ⟨k, hk⟩ := exists_one_of_sum_one (f := fun a => v.x a i) (fun a => h.hx_bin a i)
    (h.hin i)
  by_cases hkd : k = depot p
  · subst hkd
    exact Or.inl hk
  · right
    have := step h k i hi
    have := h.hu_lo k hkd
    omega

/-- A city not right before the depot has `u ≤ n - 1`. -/
private lemma up {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
    (_hi : i ≠ depot p) : v.x i (depot p) = 1 ∨ v.u i ≤ (p.n : ℤ) - 1 := by
  obtain ⟨l, hl⟩ := exists_one_of_sum_one (h.hx_bin i) (h.hout i)
  by_cases hld : l = depot p
  · subst hld
    exact Or.inl hl
  · right
    have := step h i l hld
    have := h.hu_hi l hld
    omega

private lemma x_nn {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n) : 0 ≤ v.x i j := by
  rcases h.hx_bin i j with a | a <;> omega

private lemma ne_depot_of_lt {p : Params} {i j : Fin p.n} (hij : i < j) : j ≠ depot p := by
  intro e
  have h0 : j.val = 0 := by rw [e]; rfl
  have hlt : i.val < j.val := hij
  omega

private lemma two_cycle{p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
    (hij : i < j) : v.x i j + v.x j i ≤ 1 := by
  have hn := p.hn
  have hj := ne_depot_of_lt hij
  have := h.hx_bin i j
  have := h.hx_bin j i
  by_cases hi : i = depot p
  · subst hi
    have := after_depot h j hj
    have := before_depot h j hj
    omega
  · have := step h i j hj
    have := step h j i hi
    omega

private lemma dl_row {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
    (hi : i ≠ depot p) (hj : j ≠ depot p) :
    v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j + ((p.n : ℤ) - 3) * v.x j i ≤ (p.n : ℤ) - 2 := by
  have hn := p.hn
  by_cases hij : i = j
  · subst hij
    rw [h.hx_self]
    omega
  · have := step h i j hj
    have := step h j i hi
    have := h.hu_lo i hi
    have := h.hu_lo j hj
    have := h.hu_hi i hi
    have := h.hu_hi j hj
    rcases h.hx_bin i j with a | a <;> rcases h.hx_bin j i with b | b <;> rw [a, b] <;> omega

private lemma low_row {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
    (hi : i ≠ depot p) :
    3 - v.x (depot p) i + ((p.n : ℤ) - 3) * v.x i (depot p) ≤ v.u i := by
  have hn := p.hn
  have := after_depot h i hi
  have := before_depot h i hi
  have := low h i hi
  have := h.hu_lo i hi
  rcases h.hx_bin (depot p) i with a | a <;> rcases h.hx_bin i (depot p) with b | b <;>
    rw [a, b] <;> omega

private lemma up_row {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
    (hi : i ≠ depot p) :
    v.u i ≤ ((p.n : ℤ) - 1) + v.x i (depot p) - ((p.n : ℤ) - 3) * v.x (depot p) i := by
  have hn := p.hn
  have := after_depot h i hi
  have := before_depot h i hi
  have := up h i hi
  have := h.hu_hi i hi
  rcases h.hx_bin (depot p) i with a | a <;> rcases h.hx_bin i (depot p) with b | b <;>
    rw [a, b] <;> omega

private lemma loose_row {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
    (hi : i ≠ depot p) :
    v.u i ≤ (p.n : ℤ) - ((p.n : ℤ) - 2) * v.x (depot p) i := by
  have hn := p.hn
  have := after_depot h i hi
  have := h.hu_hi i hi
  rcases h.hx_bin (depot p) i with a | a <;> rw [a] <;> omega

/-! Subtour bounds on a finset of cities. -/

private lemma arcSum_eq {p : Params} {v : Vars p} (h : Feasible p v) (T : List (Fin p.n)) :
    arcSum p v T = ∑ a ∈ T.toFinset, ∑ b ∈ T.toFinset, v.x a b := by
  unfold arcSum
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a = b
  · subst hab; simp [h.hx_self]
  · simp [hab]

private lemma out_le {p : Params} {v : Vars p} (h : Feasible p v) (T : Finset (Fin p.n))
    (a : Fin p.n) : ∑ b ∈ T, v.x a b ≤ 1 := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun b => v.x a b) (Finset.subset_univ T)
    (fun b _ _ => x_nn h a b)
  rw [h.hout a] at this
  exact this

private lemma sum_le_card {p : Params} {v : Vars p} (h : Feasible p v) (T : Finset (Fin p.n))
    (a0 : Fin p.n) (ha0 : a0 ∈ T) (hz : ∑ b ∈ T, v.x a0 b = 0) :
    ∑ a ∈ T, ∑ b ∈ T, v.x a b ≤ (T.card : ℤ) - 1 := by
  rw [← Finset.add_sum_erase T _ ha0, hz]
  have h1 : ∑ a ∈ T.erase a0, ∑ b ∈ T, v.x a b ≤ ∑ a ∈ T.erase a0, (1 : ℤ) :=
    Finset.sum_le_sum (fun a _ => out_le h T a)
  rw [Finset.sum_const, Finset.card_erase_of_mem ha0] at h1
  have hc : 1 ≤ T.card := Finset.card_pos.mpr ⟨a0, ha0⟩
  simp only [mul_one, nsmul_eq_mul] at h1
  omega

private lemma nodepot_bound {p : Params} {v : Vars p} (h : Feasible p v) (T : Finset (Fin p.n))
    (hne : T.Nonempty) (hT : ∀ a ∈ T, a ≠ depot p) :
    ∑ a ∈ T, ∑ b ∈ T, v.x a b ≤ (T.card : ℤ) - 1 := by
  obtain ⟨a0, ha0, hmax⟩ := Finset.exists_max_image T v.u hne
  apply sum_le_card h T a0 ha0
  apply Finset.sum_eq_zero
  intro b hb
  rcases h.hx_bin a0 b with e | e
  · exact e
  · exfalso
    have := step h a0 b (hT b hb)
    have := hmax b hb
    omega

private lemma depot_bound {p : Params} {v : Vars p} (h : Feasible p v) (T : Finset (Fin p.n))
    (hd : depot p ∈ T) (hc : T.card < p.n) :
    ∑ a ∈ T, ∑ b ∈ T, v.x a b ≤ (T.card : ℤ) - 1 := by
  by_contra hcon
  have hall : ∀ a ∈ T, ∑ b ∈ T, v.x a b = 1 := by
    intro a ha
    by_contra hne
    apply hcon
    apply sum_le_card h T a ha
    have h0 : 0 ≤ ∑ b ∈ T, v.x a b := Finset.sum_nonneg (fun b _ => x_nn h a b)
    have h1 := out_le h T a
    omega
  have hclos : ∀ a ∈ T, ∀ b, b ∉ T → v.x a b = 0 := by
    intro a ha b hb
    have h1 := hall a ha
    have h2 := h.hout a
    have h3 := Finset.sum_add_sum_compl T (fun b => v.x a b)
    have h4 : ∑ b ∈ Tᶜ, v.x a b = 0 := by simp only at h3; omega
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => x_nn h a b)).mp h4
    exact h5 b (Finset.mem_compl.mpr hb)
  have hall2 : ∀ k : ℕ, ∀ w, w ≠ depot p → v.u w = (k : ℤ) + 2 → w ∈ T := by
    intro k
    induction k with
    | zero =>
      intro w hw hu
      obtain ⟨q, hq⟩ := exists_one_of_sum_one (f := fun a => v.x a w)
        (fun a => h.hx_bin a w) (h.hin w)
      have hq' : v.x q w = 1 := hq
      by_cases hqd : q = depot p
      · subst hqd
        by_contra hwT
        have := hclos _ hd w hwT
        omega
      · have := step h q w hw
        have := h.hu_lo q hqd
        omega
    | succ k ih =>
      intro w hw hu
      obtain ⟨q, hq⟩ := exists_one_of_sum_one (f := fun a => v.x a w)
        (fun a => h.hx_bin a w) (h.hin w)
      have hq' : v.x q w = 1 := hq
      by_cases hqd : q = depot p
      · subst hqd
        by_contra hwT
        have := hclos _ hd w hwT
        omega
      · have := step h q w hw
        have hqT : q ∈ T := ih q hqd (by push_cast at hu; omega)
        by_contra hwT
        have := hclos q hqT w hwT
        omega
  have huniv : ∀ w, w ∈ T := by
    intro w
    by_cases hw : w = depot p
    · rw [hw]; exact hd
    · have := h.hu_lo w hw
      exact hall2 (v.u w - 2).toNat w hw (by omega)
  have : T = Finset.univ := Finset.eq_univ_of_forall huniv
  rw [this, Finset.card_univ, Fintype.card_fin] at hc
  exact lt_irrefl _ hc

/-! Facts about the lists of the cut. -/

private lemma mem_cities2 (p : Params) (x : Fin p.n) : x ∈ cities2 p ↔ x ≠ depot p := by
  simp [cities2]

private lemma nearList_ne (p : Params) (i x : Fin p.n) (hx : x ∈ nearList p i) :
    x ≠ depot p := by
  unfold nearList at hx
  rw [List.mem_mergeSort, List.mem_filter, mem_cities2] at hx
  exact hx.1

private lemma dnList_ne (p : Params) (x : Fin p.n) (hx : x ∈ dnList p) : x ≠ depot p := by
  unfold dnList at hx
  have := List.mem_of_mem_take hx
  rw [List.mem_mergeSort, mem_cities2] at this
  exact this

private lemma foldl_mem {α : Type} (g : Option α → α → Option α)
    (hg : ∀ acc j c, g acc j = some c → acc = some c ∨ c = j) (l : List α) :
    ∀ (acc : Option α) c, l.foldl g acc = some c → (acc = some c ∨ c ∈ l) := by
  induction l with
  | nil => intro acc c h; exact Or.inl h
  | cons y ys ih =>
    intro acc c h
    rcases ih (g acc y) c h with h1 | h1
    · rcases hg acc y c h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (by simp [h2])
    · exact Or.inr (List.mem_cons_of_mem _ h1)

private lemma pickMin_mem {α : Type} (f : α → ℝ) (l : List α) (b : α)
    (hb : pickMin f l = some b) : b ∈ l := by
  unfold pickMin at hb
  refine (foldl_mem _ (fun acc j c hc => ?_) l none b hb).resolve_left (by simp)
  cases acc with
  | none => right; simpa using hc.symm
  | some b' =>
    simp only at hc
    split_ifs at hc
    · right; simpa using hc.symm
    · left; exact hc

private lemma greedyStep_inv (p : Params) (P : Fin p.n → Prop)
    (st : List (Fin p.n) × List (Fin p.n)) (h1 : ∀ x ∈ st.1, P x) (h2 : ∀ x ∈ st.2, P x) :
    (∀ x ∈ (greedyStep p st).1, P x) ∧ (∀ x ∈ (greedyStep p st).2, P x) := by
  unfold greedyStep
  split
  · exact ⟨h1, h2⟩
  · rename_i b hb
    have hbm := pickMin_mem _ _ b hb
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact h1 x hx
      · subst hx; exact h2 _ hbm
    · intro x hx
      exact h2 x (List.mem_of_mem_erase hx)

private lemma greedyRun_inv (p : Params) (P : Fin p.n → Prop) (S cand : List (Fin p.n))
    (h1 : ∀ x ∈ S, P x) (h2 : ∀ x ∈ cand, P x) (k : ℕ) :
    ∀ x ∈ (greedyRun p S cand k).1, P x := by
  have key : ∀ k, (∀ x ∈ (greedyRun p S cand k).1, P x) ∧
      (∀ x ∈ (greedyRun p S cand k).2, P x) := by
    intro k
    induction k with
    | zero => exact ⟨h1, h2⟩
    | succ k ih =>
      simp only [greedyRun, Function.iterate_succ_apply'] at ih ⊢
      exact greedyStep_inv p P _ ih.1 ih.2
  exact (key k).1

private lemma greedyStep_mono (p : Params) (st : List (Fin p.n) × List (Fin p.n)) (x : Fin p.n)
    (hx : x ∈ st.1) : x ∈ (greedyStep p st).1 := by
  unfold greedyStep
  split
  · exact hx
  · simp [hx]

private lemma greedyRun_depot (p : Params) (S cand : List (Fin p.n)) (hS : depot p ∈ S)
    (k : ℕ) : depot p ∈ (greedyRun p S cand k).1 := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    simp only [greedyRun, Function.iterate_succ_apply'] at ih ⊢
    exact greedyStep_mono p _ _ ih

private lemma arcSum_tri {p : Params} {v : Vars p} (h : Feasible p v) {a b : Fin p.n}
    (ha : a ≠ depot p) (hb : b ≠ depot p) (hab : a ≠ b) :
    arcSum p v [depot p, a, b] = v.x (depot p) a + v.x a (depot p) + v.x (depot p) b
      + v.x b (depot p) + v.x a b + v.x b a := by
  rw [arcSum_eq h]
  have e : ([depot p, a, b] : List (Fin p.n)).toFinset = {depot p, a, b} := by simp
  rw [e]
  have h1 : depot p ∉ ({a, b} : Finset (Fin p.n)) := by simp [ha.symm, hb.symm]
  have h2 : a ∉ ({b} : Finset (Fin p.n)) := by simp [hab]
  simp only [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, h.hx_self]
  ring

private lemma arcSum_dup {p : Params} {v : Vars p} (h : Feasible p v) (a : Fin p.n) :
    arcSum p v [depot p, a, a] ≤ 2 := by
  rw [arcSum_eq h]
  have e : ([depot p, a, a] : List (Fin p.n)).toFinset = {depot p, a} := by simp
  rw [e]
  have h1 := h.hx_bin (depot p) a
  have h2 := h.hx_bin a (depot p)
  by_cases hd0 : a = depot p
  · subst hd0
    simp [h.hx_self]
  · have h3 : depot p ∉ ({a} : Finset (Fin p.n)) := by simp [Ne.symm hd0]
    simp only [Finset.sum_insert h3, Finset.sum_singleton, h.hx_self]
    omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hn := p.hn
  refine ⟨fun i j hij => two_cycle h i j hij, fun h6 => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hcm : ∀ x ∈ ((cities2 p).filter (fun j => decide (j ≠ i))), x ≠ depot p := by
      intro x hx
      rw [List.mem_filter, mem_cities2] at hx
      exact hx.1
    refine ⟨?_, ?_⟩
    · intro m hm hlen
      have hS := greedyRun_inv p (fun x => x ≠ depot p) [i]
        ((cities2 p).filter (fun j => decide (j ≠ i))) (by simpa using hi) hcm (m - 1)
      generalize (greedyRun p [i] ((cities2 p).filter (fun j => decide (j ≠ i))) (m - 1)).1 = L
        at hS hlen ⊢
      rw [arcSum_eq h]
      have hne : L.toFinset.Nonempty := by
        rw [List.toFinset_nonempty_iff]
        intro e
        rw [e] at hlen
        simp at hlen
        omega
      have h1 := nodepot_bound h _ hne (fun a ha => hS a (List.mem_toFinset.mp ha))
      have h2 := List.toFinset_card_le L
      omega
    · have hS : ∀ x ∈ i :: (nearList p i).take 2, x ≠ depot p := by
        intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]; exact hi
        · exact nearList_ne p i x (List.mem_of_mem_take hx)
      rw [arcSum_eq h]
      have hne : (i :: (nearList p i).take 2).toFinset.Nonempty :=
        ⟨i, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
      have h1 := nodepot_bound h _ hne (fun a ha => hS a (List.mem_toFinset.mp ha))
      have h2 := List.toFinset_card_le (i :: (nearList p i).take 2)
      omega
  · intro i hi j hj
    have hj' : j ≠ depot p := nearList_ne p i j (List.mem_of_mem_take hj)
    exact ⟨dl_row h i j hi hj', dl_row h j i hj' hi⟩
  · intro i hi
    refine ⟨?_, ?_⟩
    · split
      · exact up_row h i hi
      · exact loose_row h i hi
    · have := low_row h i hi
      omega
  · intro a b hsub
    have ha : a ∈ dnList p := hsub.subset (by simp)
    have hb : b ∈ dnList p := hsub.subset (by simp)
    have ha' := dnList_ne p a ha
    have hb' := dnList_ne p b hb
    by_cases hab : a = b
    · subst hab
      exact arcSum_dup h a
    · rw [arcSum_tri h ha' hb' hab]
      have hnn1 : ∀ k, 0 ≤ v.x (depot p) k := fun k => x_nn h _ k
      have hnn2 : ∀ k, 0 ≤ (fun a => v.x a (depot p)) k := fun k => x_nn h k _
      have ho := pair_le hnn1 hab
      have hI := pair_le hnn2 hab
      rw [h.hout] at ho
      rw [h.hin] at hI
      have := h.hx_bin (depot p) a
      have := h.hx_bin a (depot p)
      have := h.hx_bin (depot p) b
      have := h.hx_bin b (depot p)
      have := h.hx_bin a b
      have := h.hx_bin b a
      have := after_depot h a ha'
      have := before_depot h a ha'
      have := after_depot h b hb'
      have := before_depot h b hb'
      have := step h a b hb'
      have := step h b a ha'
      omega
  · intro hlen h4
    have hdep := greedyRun_depot p [depot p] (cities2 p) (by simp) 3
    generalize (greedyRun p [depot p] (cities2 p) 3).1 = L at hdep hlen ⊢
    rw [arcSum_eq h]
    have h2 := List.toFinset_card_le L
    have h1 := depot_bound h L.toFinset (List.mem_toFinset.mpr hdep) (by omega)
    omega

end EvoCut.Tsp.CutProof
