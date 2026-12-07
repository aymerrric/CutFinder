/- LIBRARY LABELS
name:       tsp_sonnet-recall_dindon_20261123_010835_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_sonnet-recall_dindon_20261123_010835_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This adds the Gavish–Graves single-commodity flow, with auxiliary variables f[i,j] ≥ 0 for the flow on each arc. The depot sends n-1 units into the tour. Every other city consumes exactly one unit, so inflow minus outflow equals 1. Flow can only use selected arcs: f[1,j] ≤ (n-1)·x[1,j] and f[i,j] ≤ (n-2)·x[i,j] for non-depot i and j. No flow returns to the depot, so f[i,1] = 0. In an integer tour,...
families:   flow formulation
labels:     Gavish-Graves single-commodity flow; flow conservation at non-depot nodes; arc flow linking bounds x <= f <= (n-1)x; depot outflow of n-1 units; no flow into depot
techniques: each node has exactly one successor since row sums of binaries equal 1; sum of binaries equal to 1 has one nonzero term; successor map is injective by column-sum equality, hence bijective on a finite set; MTZ slack telescopes: summing u(next i) - u i - 1 over a permutation gives -n; nonnegative slacks summing to zero are all zero, so u increases by exactly 1 along each tour arc; last node before the depot has u = n; define flow as f i j = x i j * (n - u i), the remaining load after node i; verify flow conservation by picking the unique predecessor and using u k = u pi + 1
summary:    The cut asserts the existence of a continuous arc flow satisfying the Gavish-Graves single-commodity constraints: the depot sends n-1 units, each other node consumes one unit, nothing flows into the depot, and flow on an arc is bounded between x and (n-1)x (or (n-2)x off the depot). The proof shows the binary assignment variables define a successor permutation, uses MTZ telescoping to show positions increase by exactly 1 along the tour, then takes f i j = x i j (n - u i) as the witness and checks each constraint directly.
lines:      271 (proof part 249)
prover:     sonnet agent   source: tsp_sonnet-recall_dindon_20261123_010835_sonnet_agent   added: 2026-12-06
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
  lemma x_one (h : Feasible p v) {i j : Fin p.n} (hx : v.x i j = 1) : nxt h i = j
  lemma step1 (h : Feasible p v) {i j : Fin p.n} (hj : j ≠ depot p) (hx : v.x i j = 1)
  lemma before_depot' (h : Feasible p v) (i : Fin p.n)
  lemma flow_ex (h : Feasible p v) : ∃ f : Fin p.n → Fin p.n → ℝ,
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Gavish–Graves single-commodity flow cut, with an auxiliary arc flow `f` (continuous, `≥ 0` on arcs `i ≠ j`). -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∃ f : Fin p.n → Fin p.n → ℝ,
    (∀ i j : Fin p.n, i ≠ j → 0 ≤ f i j) ∧
    (∑ j ∈ Finset.univ.filter (fun j : Fin p.n => j ≠ depot p), f (depot p) j = (p.n : ℝ) - 1) ∧
    (∀ i : Fin p.n, i ≠ depot p → f i (depot p) = 0) ∧
    (∀ i : Fin p.n, i ≠ depot p →
      (∑ j ∈ Finset.univ.filter (fun j : Fin p.n => j ≠ i), f j i)
        - (∑ j ∈ Finset.univ.filter (fun j : Fin p.n => j ≠ depot p ∧ j ≠ i), f i j) = 1) ∧
    (∀ i j : Fin p.n, i ≠ j → j ≠ depot p →
      (i = depot p →
        f i j ≤ ((p.n : ℝ) - 1) * (v.x i j : ℝ) ∧ (v.x i j : ℝ) ≤ f i j) ∧
      (i ≠ depot p →
        f i j ≤ ((p.n : ℝ) - 2) * (v.x i j : ℝ) ∧ (v.x i j : ℝ) ≤ f i j))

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

private lemma x_one (h : Feasible p v) {i j : Fin p.n} (hx : v.x i j = 1) : nxt h i = j := by
  by_contra hne
  have := x_eq h i j
  rw [if_neg (fun e => hne e.symm)] at this
  omega

/-- When `x i j = 1` and `j` is not the depot, `u i + 1 = u j`. -/
private lemma step1 (h : Feasible p v) {i j : Fin p.n} (hj : j ≠ depot p) (hx : v.x i j = 1) :
    v.u j = v.u i + 1 := by
  have e := x_one h hx
  have hj' : nxt h i ≠ depot p := by rw [e]; exact hj
  have := u_nxt h hj'
  rwa [e] at this

private lemma before_depot' (h : Feasible p v) (i : Fin p.n) :
    v.x i (depot p) = 0 ∨ v.u i = p.n := by
  rcases h.hx_bin i (depot p) with a | a
  · exact Or.inl a
  · exact Or.inr (u_last h (x_one h a))

private lemma flow_ex (h : Feasible p v) : ∃ f : Fin p.n → Fin p.n → ℝ,
    (∀ i j : Fin p.n, i ≠ j → 0 ≤ f i j) ∧
    (∑ j ∈ Finset.univ.filter (fun j : Fin p.n => j ≠ depot p), f (depot p) j
        = (p.n : ℝ) - 1) ∧
    (∀ i : Fin p.n, i ≠ depot p → f i (depot p) = 0) ∧
    (∀ k : Fin p.n, k ≠ depot p →
      (∑ i ∈ (Finset.univ : Finset (Fin p.n)).filter (fun i => i ≠ k), f i k)
        - (∑ j ∈ (Finset.univ : Finset (Fin p.n)).filter (fun j => j ≠ depot p ∧ j ≠ k), f k j)
        = 1) ∧
    (∀ i j : Fin p.n, i ≠ j → j ≠ depot p →
      (i = depot p →
        f i j ≤ ((p.n : ℝ) - 1) * (v.x i j : ℝ) ∧ (v.x i j : ℝ) ≤ f i j) ∧
      (i ≠ depot p →
        f i j ≤ ((p.n : ℝ) - 2) * (v.x i j : ℝ) ∧ (v.x i j : ℝ) ≤ f i j)) := by
  have hlo : ∀ i, i ≠ depot p → (2 : ℝ) ≤ v.u i := fun i hi => by exact_mod_cast h.hu_lo i hi
  have hhi : ∀ i, i ≠ depot p → (v.u i : ℝ) ≤ p.n := fun i hi => by exact_mod_cast h.hu_hi i hi
  have hud : (v.u (depot p) : ℝ) = 1 := by exact_mod_cast h.hu_depot
  have hn4 : (4 : ℝ) ≤ p.n := by exact_mod_cast p.hn
  refine ⟨fun i j => (v.x i j : ℝ) * ((p.n : ℝ) - v.u i), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    rcases h.hx_bin i j with a | a <;> simp only [a, Int.cast_zero, Int.cast_one]
    · linarith
    · by_cases hi : i = depot p
      · subst hi; rw [hud]; linarith
      · have := hhi i hi; linarith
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
  · intro i hi
    dsimp only
    rcases before_depot' h i with a | a
    · rw [a]; simp
    · have : (v.u i : ℝ) = p.n := by exact_mod_cast a
      rw [this]; ring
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
  · intro i j hij hj
    dsimp only
    have hcase : v.x i j = 0 ∨ (v.x i j = 1 ∧ v.u j = v.u i + 1) := by
      rcases h.hx_bin i j with a | a
      · exact Or.inl a
      · exact Or.inr ⟨a, step1 h hj a⟩
    have huj : (v.u j : ℝ) ≤ p.n := hhi j hj
    constructor
    · intro hi
      subst hi
      rcases hcase with a | ⟨a, b⟩
      · simp [a]
      · have : (v.u j : ℝ) = v.u (depot p) + 1 := by exact_mod_cast b
        simp only [a, Int.cast_one]
        constructor <;> linarith
    · intro hi
      have := hlo i hi
      rcases hcase with a | ⟨a, b⟩
      · simp [a]
      · have : (v.u j : ℝ) = v.u i + 1 := by exact_mod_cast b
        simp only [a, Int.cast_one]
        constructor <;> linarith

end Tour

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have h : Feasible p v := h
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := flow_ex h
  exact ⟨f, f1, f2, f3, f4, f5⟩

end EvoCut.Tsp.CutProof
