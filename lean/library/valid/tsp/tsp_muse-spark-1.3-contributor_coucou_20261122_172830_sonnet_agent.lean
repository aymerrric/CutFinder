/- LIBRARY LABELS
name:       tsp_muse-spark-1.3-contributor_coucou_20261122_172830_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_muse-spark-1.3-contributor_coucou_20261122_172830_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Crossover keeping the least-risky strengths of both parents in one light skeleton: consensus depot anchoring with Parent 1's tighter predecessor/successor fixing and O(n) depot 2-cycles, Parent 1's single-commodity flow with supply n-1, flow conservation, exact depot equality f[1,j]=(n-1)x[1,j] and tight n-2 cap as the bound engine plus sparse f>=x, Parent 1's sparse Desrochers-Laporte lift on a s...
families:   depot position bounds; 2-cycle elimination; lifted MTZ; flow formulation; subtour on 3 nodes; subtour on node sets
labels:     lifted MTZ bounds on depot arcs; 2-cycle elimination; lifted MTZ with reverse-arc coefficient on nearest-neighbour arcs; single-commodity flow formulation with arc-linking bounds; triangle (3-cycle) elimination on neighbour triples; subtour elimination on small node sets (DFJ)
techniques: every city has exactly one successor since a sum of binaries equal to 1 has one nonzero term; successor map is injective hence bijective on a finite set; MTZ positions increase by exactly one along each non-depot-returning arc (telescoping sum of nonnegative slacks equals zero); the city whose successor is the depot has position n; the city after the depot has position 2 and any city not following the depot has position at least 3; a successor-closed nonempty set contains the depot and has at least n elements, so a proper subset satisfies the DFJ inequality; explicit flow f(i,j) = x(i,j) * (n - u(i)) satisfies the flow conservation and linking constraints (existential witness); case analysis on binary values of x(i,j), x(j,i) combined with omega/linarith on position bounds
summary:    The cut collects lifted MTZ bounds on depot arcs, 2-cycle and triangle elimination on nearest-neighbour pairs and triples, a single-commodity flow system with an existentially quantified flow, and DFJ subtour bounds on small sets. The proof extracts the tour as a bijective successor function from the assignment constraints, shows MTZ positions increase by one along it (via a telescoping argument), derives DFJ from the closed-set cardinality bound, and witnesses the flow as x(i,j)(n-u(i)) before discharging each inequality by binary case splits and linear arithmetic.
lines:      458 (proof part 403)
prover:     sonnet agent   source: tsp_muse-spark-1.3-contributor_coucou_20261122_172830_sonnet_agent   added: 2026-11-30
lemmas:
  def cutK (p : Params) : ℕ := min 6 (p.n - 1)
  def cutKt (p : Params) : ℕ := min 4 (cutK p)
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
  lemma neigh_ne {p : Params} {i j : Fin p.n} (hj : j ∈ cutNeigh p i) : j ≠ i
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Number of nearest neighbours used: `K = min 6 (n-1)`. -/
def cutK (p : Params) : ℕ := min 6 (p.n - 1)

/-- Number of neighbours used for triples: `Kt = min 4 K`. -/
def cutKt (p : Params) : ℕ := min 4 (cutK p)

/-- The Python `neigh[i]`: the `K` nearest cities to `i`, sorted by cost with a stable tie-break by index. -/
noncomputable def cutNeigh (p : Params) (i : Fin p.n) : List (Fin p.n) :=
  by
    classical
    exact (((List.finRange p.n).filter (fun j => decide (j ≠ i))).insertionSort
      (fun a b => p.c i a ≤ p.c i b)).take (cutK p)

/-- The cut: every constraint added by the Python code, with the flow variables `f` existentially quantified. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ j : Fin p.n, j ≠ depot p →
      (3 : ℤ) ≤ v.u j + v.x (depot p) j - ((p.n : ℤ) - 3) * v.x j (depot p)) ∧
  (∀ j : Fin p.n, j ≠ depot p →
      v.u j + ((p.n : ℤ) - 3) * v.x (depot p) j - v.x j (depot p) ≤ (p.n : ℤ) - 1) ∧
  (∀ j : Fin p.n, j ≠ depot p → v.x (depot p) j + v.x j (depot p) ≤ 1) ∧
  (∀ i : Fin p.n, i ≠ depot p → ∀ j ∈ cutNeigh p i, j ≠ depot p → j ≠ i →
      v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j + ((p.n : ℤ) - 3) * v.x j i ≤ (p.n : ℤ) - 2) ∧
  (∀ i : Fin p.n, i ≠ depot p → ∀ j ∈ cutNeigh p i, j ≠ depot p → j ≠ i →
      v.u j - v.u i + ((p.n : ℤ) - 3) * v.x i j ≤ (p.n : ℤ) - 2) ∧
  (∃ f : Fin p.n → Fin p.n → ℝ,
    (∀ i j : Fin p.n, i ≠ j → j ≠ depot p → 0 ≤ f i j ∧ f i j ≤ (p.n : ℝ) - 1) ∧
    (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i ≠ j → f i j ≤ (p.n : ℝ) - 2) ∧
    (∑ j ∈ (Finset.univ : Finset (Fin p.n)).filter (fun j => j ≠ depot p), f (depot p) j
        = (p.n : ℝ) - 1) ∧
    (∀ k : Fin p.n, k ≠ depot p →
      (∑ i ∈ (Finset.univ : Finset (Fin p.n)).filter (fun i => i ≠ k), f i k)
        - (∑ j ∈ (Finset.univ : Finset (Fin p.n)).filter (fun j => j ≠ depot p ∧ j ≠ k), f k j)
        = 1) ∧
    (∀ j : Fin p.n, j ≠ depot p → f (depot p) j = ((p.n : ℝ) - 1) * (v.x (depot p) j : ℝ)) ∧
    (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i ≠ j →
      f i j ≤ ((p.n : ℝ) - 2) * (v.x i j : ℝ)) ∧
    (∀ i : Fin p.n, i ≠ depot p → ∀ j ∈ cutNeigh p i, j ≠ depot p → j ≠ i →
      (v.x i j : ℝ) ≤ f i j)) ∧
  (∀ i : Fin p.n, i ≠ depot p → ∀ j ∈ cutNeigh p i, j ≠ depot p → j ≠ i →
      v.x i j + v.x j i ≤ 1) ∧
  (∀ i aa bb : Fin p.n, aa ∈ (cutNeigh p i).take (cutKt p) → bb ∈ (cutNeigh p i).take (cutKt p) →
      aa ≠ bb → (bb ∈ cutNeigh p aa ∨ aa ∈ cutNeigh p bb) →
      v.x i aa + v.x aa i + v.x i bb + v.x bb i + v.x aa bb + v.x bb aa ≤ 2) ∧
  (3 < p.n → ∀ i : Fin p.n, True) ∧
  (4 < p.n → ∀ i : Fin p.n, ((cutNeigh p i).take 3).length = 3 →
      ∑ a ∈ insert i ((cutNeigh p i).take 3).toFinset,
        ∑ b ∈ (insert i ((cutNeigh p i).take 3).toFinset).filter (fun b => b ≠ a), v.x a b ≤ 3)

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
    (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i ≠ j → f i j ≤ (p.n : ℝ) - 2) ∧
    (∑ j ∈ (Finset.univ : Finset (Fin p.n)).filter (fun j => j ≠ depot p), f (depot p) j
        = (p.n : ℝ) - 1) ∧
    (∀ k : Fin p.n, k ≠ depot p →
      (∑ i ∈ (Finset.univ : Finset (Fin p.n)).filter (fun i => i ≠ k), f i k)
        - (∑ j ∈ (Finset.univ : Finset (Fin p.n)).filter (fun j => j ≠ depot p ∧ j ≠ k), f k j)
        = 1) ∧
    (∀ j : Fin p.n, j ≠ depot p → f (depot p) j = ((p.n : ℝ) - 1) * (v.x (depot p) j : ℝ)) ∧
    (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i ≠ j →
      f i j ≤ ((p.n : ℝ) - 2) * (v.x i j : ℝ)) ∧
    (∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → j ≠ i → (v.x i j : ℝ) ≤ f i j) := by
  have hlo : ∀ i, i ≠ depot p → (2 : ℝ) ≤ v.u i := fun i hi => by exact_mod_cast h.hu_lo i hi
  have hhi : ∀ i, i ≠ depot p → (v.u i : ℝ) ≤ p.n := fun i hi => by exact_mod_cast h.hu_hi i hi
  have hud : (v.u (depot p) : ℝ) = 1 := by exact_mod_cast h.hu_depot
  have hn4 : (4 : ℝ) ≤ p.n := by exact_mod_cast p.hn
  refine ⟨fun i j => (v.x i j : ℝ) * ((p.n : ℝ) - v.u i), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij hj
    dsimp only
    rcases h.hx_bin i j with a | a <;> simp only [a, Int.cast_zero, Int.cast_one]
    · constructor <;> linarith
    · by_cases hi : i = depot p
      · subst hi; rw [hud]; constructor <;> linarith
      · have := hlo i hi; have := hhi i hi; constructor <;> linarith
  · intro i j hi hj hij
    dsimp only
    have := hlo i hi; have := hhi i hi
    rcases h.hx_bin i j with a | a <;> simp only [a, Int.cast_zero, Int.cast_one] <;> linarith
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
  · intro i j hi hj hji
    dsimp only
    rcases step h i j hj with a | a
    · rw [a]; simp
    · rcases h.hx_bin i j with b | b
      · rw [b]; simp
      · have := h.hu_hi j hj
        have h1 : v.u i + 1 ≤ p.n := by omega
        have h2 : (v.u i : ℝ) + 1 ≤ p.n := by exact_mod_cast h1
        simp only [b, Int.cast_one]; linarith

private lemma pair_le (h : Feasible p v) {i j : Fin p.n} (hij : i ≠ j) :
    v.x i j + v.x j i ≤ 1 := by
  have := dfj' h {i, j} ⟨i, by simp⟩ (by rw [Finset.card_pair hij]; have := p.hn; omega)
  simp only [Finset.sum_pair hij, h.hx_self, Finset.card_pair hij] at this
  push_cast at this
  omega

end Tour

private lemma neigh_ne {p : Params} {i j : Fin p.n} (hj : j ∈ cutNeigh p i) : j ≠ i := by
  classical
  unfold cutNeigh at hj
  have h1 := List.mem_of_mem_take hj
  have := (List.perm_insertionSort (fun a b => p.c i a ≤ p.c i b)
    ((List.finRange p.n).filter (fun j => decide (j ≠ i)))).mem_iff.1 h1
  simpa using this

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have h : Feasible p v := h
  have hn := p.hn
  have hdu := h.hu_depot
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have := after_depot h j hj
    have := before_depot h j
    have := low h j hj
    have := h.hu_lo j hj
    rcases h.hx_bin (depot p) j with a | a <;> rcases h.hx_bin j (depot p) with b | b <;>
      rw [a, b] <;> omega
  · intro j hj
    have := after_depot h j hj
    have := before_depot h j
    have := up h j
    have := h.hu_hi j hj
    rcases h.hx_bin (depot p) j with a | a <;> rcases h.hx_bin j (depot p) with b | b <;>
      rw [a, b] <;> omega
  · intro j hj
    exact pair_le h (Ne.symm hj)
  · intro i hi j _ hj hij
    have := step h i j hj
    have := step h j i hi
    have := h.hu_lo i hi
    have := h.hu_lo j hj
    have := h.hu_hi i hi
    have := h.hu_hi j hj
    rcases h.hx_bin i j with a | a <;> rcases h.hx_bin j i with b | b <;> rw [a, b] <;> omega
  · intro i hi j _ hj hij
    have := step h i j hj
    have := h.hu_lo i hi
    have := h.hu_hi j hj
    rcases h.hx_bin i j with a | a <;> rw [a] <;> omega
  · obtain ⟨f, hf⟩ := flow_ex h
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hf
    exact ⟨f, f1, f2, f3, f4, f5, f6, fun i hi j _ hj hji => f7 i j hi hj hji⟩
  · intro i hi j hj _ hij
    exact pair_le h (Ne.symm hij)
  · intro i aa bb haa hbb hab _
    have h1 := neigh_ne (List.mem_of_mem_take haa)
    have h2 := neigh_ne (List.mem_of_mem_take hbb)
    have hc : ({i, aa, bb} : Finset (Fin p.n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h1.symm, h2.symm]), Finset.card_pair hab]
    have := dfj' h {i, aa, bb} ⟨i, by simp⟩ (by omega)
    rw [hc, Finset.sum_insert (by simp [h1.symm, h2.symm]), Finset.sum_pair hab,
      Finset.sum_insert (by simp [h1.symm, h2.symm]), Finset.sum_pair hab,
      Finset.sum_insert (by simp [h1.symm, h2.symm]), Finset.sum_pair hab,
      Finset.sum_insert (by simp [h1.symm, h2.symm]), Finset.sum_pair hab] at this
    simp only [h.hx_self] at this
    push_cast at this
    omega
  · intro _ i; trivial
  · intro h4 i _
    set S := insert i (((cutNeigh p i).take 3).toFinset) with hS
    have hcard : S.card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have h1 := List.toFinset_card_le ((cutNeigh p i).take 3)
      have h2 : ((cutNeigh p i).take 3).length ≤ 3 := by simp
      omega
    have e : ∀ a, S.filter (fun b => b ≠ a) = S.erase a := fun a => Finset.filter_ne' S a
    simp only [e]
    have := dfj h S ⟨i, by simp [hS]⟩ (by omega)
    omega

end EvoCut.Tsp.CutProof
