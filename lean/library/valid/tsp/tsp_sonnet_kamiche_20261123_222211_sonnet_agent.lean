/- LIBRARY LABELS
name:       tsp_sonnet_kamiche_20261123_222211_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_sonnet_kamiche_20261123_222211_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       I keep the parent's structure (nearest-neighbour SECs, lifted two-cycle MTZ rows on mutual-near pairs, depot bounds on u) and add two light families. The first is the window (i, nb0, nb2, nb3), a local SEC like the existing ones. The second is the 2-cycle elimination x[p,q] + x[q,p] <= 1 on the mutual-near pairs. It is the |S|=2 case of the SEC and holds because a tour with n >= 3 never uses both ...
families:   subtour on node sets; 2-cycle elimination; lifted MTZ; depot position bounds
labels:     subtour elimination on node sets (DFJ); 2-cycle elimination (x_ij + x_ji <= 1); lifted MTZ constraints on neighbor pairs (Desrochers-Laporte); lifted MTZ lower bounds on depot-adjacent positions; lifted MTZ upper bounds on depot-adjacent positions
techniques: a 0/1 family summing to 1 has at most one nonzero term, so each city has a unique successor; successor map is injective hence bijective on a finite set; MTZ positions increase by exactly one along every arc not entering the depot (telescoping sum of nonnegative slacks equals zero); the city entering the depot has position n; a nonempty successor-closed set contains all cities (max-position argument plus induction on positions); a proper subset has at least one city whose successor leaves it, so arcs inside are at most |S|-1; no 2-cycles since {i, succ i} would be successor-closed with fewer than n cities; case split on whether j is the depot's successor, the depot's predecessor, or neither, then linear arithmetic on u
summary:    The cut collects subtour elimination rows on small neighbor-based city sets, 2-cycle bounds and lifted MTZ inequalities on neighbor pairs, and lifted MTZ bounds linking u_j to the arcs between the depot and j. The proof builds the successor function of the feasible tour, shows it is a bijection with positions increasing by one along arcs, and derives each inequality by case analysis on successor relations followed by omega.
lines:      329 (proof part 274)
prover:     sonnet agent   source: tsp_sonnet_kamiche_20261123_222211_sonnet_agent   added: 2026-12-06
lemmas:
  def nbKey (p : Params) (i j : Fin p.n) : ℝ := p.c i j + p.c j i
  def secOK (p : Params) (v : Vars p) (S : Finset (Fin p.n)) : Prop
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
  lemma dl1 (h : Feasible p v) {i j : Fin p.n} (hi : i ≠ depot p) (hj : j ≠ depot p)
  lemma sec_ok (h : Feasible p v) (S : Finset (Fin p.n)) : secOK p v S
  lemma u_ge3 (h : Feasible p v) {j : Fin p.n} (hj : j ≠ depot p)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Sort key used by the Python code: `c[i,j] + c[j,i]`. -/
def nbKey (p : Params) (i j : Fin p.n) : ℝ := p.c i j + p.c j i

open Classical in
/-- Cities other than `i`, stably sorted by `nbKey` (non-strict `≤` keeps the original order on ties, like Python's `sorted`). -/
noncomputable def nbList (p : Params) (i : Fin p.n) : List (Fin p.n) :=
  (((List.finRange p.n).filter (fun j => decide (j ≠ i))).insertionSort
    (fun a b => nbKey p i a ≤ nbKey p i b))

/-- `nbs[i][k]` of the Python code, 0-indexed. -/
noncomputable def nb (p : Params) (i : Fin p.n) (k : ℕ) : Fin p.n := (nbList p i).getD k i

/-- The vertex sets passed to `add_sec` for city `i`. -/
noncomputable def secSets (p : Params) (i : Fin p.n) : List (Finset (Fin p.n)) :=
  [ {i, nb p i 0, nb p i 1},
    {i, nb p i 0, nb p i 2},
    {i, nb p i 1, nb p i 2},
    {i, nb p i 0, nb p i 1, nb p i 2},
    {i, nb p i 0, nb p i 1, nb p i 2, nb p i 3},
    {i, nb p i 0, nb p i 1, nb p i 2, nb p i 3, nb p i 4},
    {i, nb p i 1, nb p i 2, nb p i 3},
    {i, nb p i 0, nb p i 1, nb p i 3},
    {i, nb p i 0, nb p i 2, nb p i 3},
    {i, nb p i 0, nb p (nb p i 0) 0},
    {i, nb p i 0, nb p (nb p i 0) 0, nb p (nb p i 0) 1} ]

/-- The subtour elimination row for `S` (added only if `3 ≤ |S| < n`). -/
def secOK (p : Params) (v : Vars p) (S : Finset (Fin p.n)) : Prop :=
  3 ≤ S.card → S.card < p.n →
    ∑ a ∈ S, ∑ b ∈ S, (if a ≠ b then v.x a b else 0) ≤ (S.card : ℤ) - 1

/-- `j` generates the pair `{i, j}` in the Python `pairs` set when scanning city `i`. -/
noncomputable def pairRel (p : Params) (i j : Fin p.n) : Prop :=
  j = nb p i 0 ∨ ((j = nb p i 1 ∨ j = nb p i 2) ∧ ∃ k : ℕ, k < 3 ∧ nb p j k = i)

/-- The cut: every constraint added by the Python code (only when `n ≥ 8`). -/
noncomputable def Cut (p : Params) (v : Vars p) : Prop :=
  8 ≤ p.n →
    (∀ i : Fin p.n, ∀ S ∈ secSets p i, secOK p v S) ∧
    (∀ a b : Fin p.n, a ≠ b → (pairRel p a b ∨ pairRel p b a) →
      v.x a b + v.x b a ≤ 1 ∧
      (a ≠ depot p → b ≠ depot p →
        v.u a - v.u b + ((p.n : ℤ) - 1) * v.x a b + ((p.n : ℤ) - 3) * v.x b a ≤ (p.n : ℤ) - 2)) ∧
    (∀ j : Fin p.n, j ≠ depot p →
      3 - v.x (depot p) j + ((p.n : ℤ) - 3) * v.x j (depot p) ≤ v.u j) ∧
    (∀ j : Fin p.n, j ≠ depot p →
      v.u j ≤ (p.n : ℤ) - 1 - ((p.n : ℤ) - 3) * v.x (depot p) j + v.x j (depot p))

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

private lemma sec_ok (h : Feasible p v) (S : Finset (Fin p.n)) : secOK p v S := by
  intro h3 hlt
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have := dfj h S hne hlt
  have e : ∀ a ∈ S, ∑ b ∈ S, (if a ≠ b then v.x a b else 0) =
      ∑ b ∈ S.filter (fun b => b ≠ a), v.x a b := by
    intro a _
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun b _ => by simp only [ne_comm])
  rw [Finset.sum_congr rfl e]
  exact this

/-- Position 2 is the successor of the depot; otherwise the position is at least 3. -/
private lemma u_ge3 (h : Feasible p v) {j : Fin p.n} (hj : j ≠ depot p)
    (hx : v.x (depot p) j = 0) : 3 ≤ v.u j := by
  obtain ⟨i, hi⟩ := (nxt_bij h).2 j
  by_cases hid : i = depot p
  · rw [x_eq h (depot p) j] at hx
    rw [hid] at hi
    simp [hi] at hx
  · have := u_nxt h (show nxt h i ≠ depot p by rw [hi]; exact hj)
    rw [hi] at this
    have := h.hu_lo i hid
    omega

end Tour

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h _
  refine ⟨fun i S _ => sec_ok h S, ?_, ?_, ?_⟩
  · intro a b hab _
    refine ⟨?_, fun ha hb => dl1 h ha hb⟩
    rw [x_eq h a b, x_eq h b a]
    split_ifs with e1 e2 e2
    · exfalso; exact no2 h a (by rw [← e1, ← e2])
    all_goals omega
  · intro j hj
    have a1 := h.hu_lo j hj
    have a2 := h.hu_hi j hj
    have g3 := u_ge3 h hj
    have hn := p.hn
    have e1 := x_eq h (depot p) j
    have e2 := x_eq h j (depot p)
    by_cases c1 : j = nxt h (depot p)
    · have := u_nxt h (show nxt h (depot p) ≠ depot p by rw [← c1]; exact hj)
      rw [← c1, h.hu_depot] at this
      have h2 : v.x j (depot p) = 0 := by
        rw [e2]; rw [if_neg]; intro e; exact no2 h (depot p) (by rw [← c1, e])
      rw [if_pos c1] at e1
      rw [e1, h2]; omega
    · rw [if_neg c1] at e1
      by_cases c2 : depot p = nxt h j
      · have := u_last h c2.symm
        rw [if_pos c2] at e2
        rw [e1, e2]; omega
      · rw [if_neg c2] at e2
        have := g3 e1
        rw [e1, e2]; omega
  · intro j hj
    have a1 := h.hu_lo j hj
    have a2 := h.hu_hi j hj
    have hn := p.hn
    have e1 := x_eq h (depot p) j
    have e2 := x_eq h j (depot p)
    by_cases c1 : j = nxt h (depot p)
    · have := u_nxt h (show nxt h (depot p) ≠ depot p by rw [← c1]; exact hj)
      rw [← c1, h.hu_depot] at this
      have h2 : v.x j (depot p) = 0 := by
        rw [e2]; rw [if_neg]; intro e; exact no2 h (depot p) (by rw [← c1, e])
      rw [if_pos c1] at e1
      rw [e1, h2]; omega
    · rw [if_neg c1] at e1
      by_cases c2 : depot p = nxt h j
      · have := u_last h c2.symm
        rw [if_pos c2] at e2
        rw [e1, e2]; omega
      · rw [if_neg c2] at e2
        have := u_nxt h (show nxt h j ≠ depot p by exact fun e => c2 e.symm)
        have := h.hu_hi _ (show nxt h j ≠ depot p from fun e => c2 e.symm)
        rw [e1, e2]; omega

end EvoCut.Tsp.CutProof
