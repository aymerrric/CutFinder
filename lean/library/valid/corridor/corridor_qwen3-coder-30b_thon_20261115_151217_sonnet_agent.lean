/- LIBRARY LABELS
name:       corridor_qwen3-coder-30b_thon_20261115_151217_sonnet_agent
claim:      valid
problem:    corridor
python:     corridor_qwen3-coder-30b_thon_20261115_151217_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This hybrid cut combines the connectivity enforcement of Parent 2 (ensuring each reserve has at least one adjacent purchased cell) with the flow conservation strengthening of Parent 1 (adding bounds on flow entering cells). The new cut strengthens the model by ensuring that if a reserve is part of the solution, it must be connected through purchased adjacent cells, while also reinforcing the flow ...
families:   neighbour and ring covering; flow linking
labels:     neighbour and ring covering; flow linking
techniques: flow on an arc is at most n times x of its tail: if tail unbought, all inflow is zero by arc capacity, so balance forces outflow zero; flow on an arc is at most n times x of its head, which is the arc capacity constraint directly; binary x is nonnegative and at most 1, so n*x bounds follow by case split on x=0 or 1; bought nodes are connected to the root: a bought component not reaching the root would have net inflow requirement with no source; summing flow balance over a component T not containing the root gives inflow <= outflow, but outflow from T to bought nodes is zero, contradicting card T > 0; arcs leaving a closed set T into unbought nodes carry zero flow; any two bought nodes are linked by a path of adjacent bought nodes (ReflTransGen), so a bought node has a bought neighbour when another bought node exists; two distinct reserves exist, so a reserve has a bought neighbour; one edge term in the sum is at least 1 and other terms are nonnegative (single_le_sum)
summary:    The cut says each reserve node has at least one bought neighbour, and the flow on every arc is at most n times x of both its tail and its head. The proof shows flow is zero out of unbought nodes using balance and arc capacity, derives that all bought nodes are connected to the root by a flow-conservation argument over a minimal unreachable set, then uses connectivity with a second reserve to find a bought neighbour and lower-bounds the edge sum by one term.
lines:      203 (proof part 187)
prover:     sonnet agent   source: corridor_qwen3-coder-30b_thon_20261115_151217_sonnet_agent   added: 2026-12-07
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  def adjR (p : Params) (a b : Fin p.n) : Prop
  lemma adjR_symm' {p : Params} {a b : Fin p.n} (h : adjR p a b) : adjR p b a
  lemma arc_adj (p : Params) (a : Arc p) : adjR p (tail p a) (head p a)
  def Rb (p : Params) (v : Vars p) (a b : Fin p.n) : Prop
  lemma Rb_symm {p : Params} {v : Vars p} : Symmetric (Rb p v)
  lemma rtg_symm {p : Params} {v : Vars p} {a b : Fin p.n}
  lemma x_nn {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma x_le_one {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma root_bought {p : Params} {v : Vars p} (h : Feasible p v) : v.x (root p) = 1
  lemma flow_out {p : Params} {v : Vars p} (h : Feasible p v) (a : Arc p)
  lemma connected {p : Params} {v : Vars p} (h : Feasible p v) (w : Fin p.n)
  lemma conn2 {p : Params} {v : Vars p} (h : Feasible p v) {a b : Fin p.n}
  lemma bought_nbr {p : Params} {v : Vars p} (h : Feasible p v) {a b : Fin p.n}
  lemma reserve_nbr {p : Params} {v : Vars p} (h : Feasible p v) (r : Fin p.nR)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Corridor

open BigOperators Finset

namespace EvoCut.Corridor.CutProof

/-- The cut as the Python code adds it: each reserve has a bought neighbour, and flow on an arc is at most n times x of its tail and of its head. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ r : Fin p.nR,
    (1 : ℝ) ≤ ∑ e : Fin p.m,
      ((if p.eu e = p.reserve r then (v.x (p.ev e) : ℝ) else 0) +
       (if p.ev e = p.reserve r then (v.x (p.eu e) : ℝ) else 0))) ∧
  (∀ a : Arc p, v.f a ≤ (p.n : ℝ) * (v.x (tail p a) : ℝ)) ∧
  (∀ a : Arc p, v.f a ≤ (p.n : ℝ) * (v.x (head p a) : ℝ))

open Classical

private def adjR (p : Params) (a b : Fin p.n) : Prop :=
  ∃ e, (p.eu e = a ∧ p.ev e = b) ∨ (p.ev e = a ∧ p.eu e = b)

private lemma adjR_symm' {p : Params} {a b : Fin p.n} (h : adjR p a b) : adjR p b a := by
  obtain ⟨e, he⟩ := h
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨e, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨e, Or.inl ⟨h2, h1⟩⟩

private lemma arc_adj (p : Params) (a : Arc p) : adjR p (tail p a) (head p a) := by
  unfold tail head
  split_ifs
  · exact ⟨a.1, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨a.1, Or.inl ⟨rfl, rfl⟩⟩

private def Rb (p : Params) (v : Vars p) (a b : Fin p.n) : Prop :=
  v.x a = 1 ∧ v.x b = 1 ∧ adjR p a b

private lemma Rb_symm {p : Params} {v : Vars p} : Symmetric (Rb p v) :=
  fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, adjR_symm' h3⟩

private lemma rtg_symm {p : Params} {v : Vars p} {a b : Fin p.n}
    (h : Relation.ReflTransGen (Rb p v) a b) : Relation.ReflTransGen (Rb p v) b a :=
  Relation.ReflTransGen.symmetric Rb_symm h

private lemma x_nn {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n) :
    (0 : ℝ) ≤ (v.x i : ℝ) := by
  rcases h.hx_bin i with h0 | h0 <;> simp [h0]

private lemma x_le_one {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n) :
    (v.x i : ℝ) ≤ 1 := by
  rcases h.hx_bin i with h0 | h0 <;> simp [h0]

private lemma root_bought {p : Params} {v : Vars p} (h : Feasible p v) : v.x (root p) = 1 :=
  h.hreserve ⟨0, p.hnR⟩

private lemma flow_out {p : Params} {v : Vars p} (h : Feasible p v) (a : Arc p) :
    v.f a ≤ (p.n : ℝ) * (v.x (tail p a) : ℝ) := by
  rcases h.hx_bin (tail p a) with h0 | h1
  · rw [h0]
    simp only [Int.cast_zero, mul_zero]
    have hbal := h.hbalance (tail p a)
    have hne : tail p a ≠ root p := by
      intro he; have := root_bought h; rw [← he, h0] at this; exact absurd this (by norm_num)
    rw [if_neg hne, h0] at hbal
    have hin : ∑ a' ∈ Finset.univ.filter (fun a' : Arc p => head p a' = tail p a), v.f a' = 0 := by
      apply Finset.sum_eq_zero
      intro a' ha'
      rw [Finset.mem_filter] at ha'
      have h1 := h.harc a'
      rw [ha'.2, h0] at h1
      simp only [Int.cast_zero, mul_zero] at h1
      exact le_antisymm h1 (h.hf_nn a')
    rw [hin] at hbal
    simp only [Int.cast_zero, zero_add, add_zero] at hbal
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => h.hf_nn a')).1 hbal.symm a
      (by simp)
    exact le_of_eq hz
  · rw [h1]
    have := h.harc a
    have h2 := x_le_one h (head p a)
    have hn : (0 : ℝ) ≤ p.n := Nat.cast_nonneg _
    simp only [Int.cast_one, mul_one]
    nlinarith [x_nn h (head p a)]

private lemma connected {p : Params} {v : Vars p} (h : Feasible p v) (w : Fin p.n)
    (hw : v.x w = 1) : Relation.ReflTransGen (Rb p v) (root p) w := by
  by_contra hcon
  set T : Finset (Fin p.n) := Finset.univ.filter
    (fun w => v.x w = 1 ∧ ¬ Relation.ReflTransGen (Rb p v) (root p) w) with hT
  have hw0T : w ∈ T := by simp [hT, hw, hcon]
  have hroot : root p ∉ T := by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
    intro _; exact Relation.ReflTransGen.refl
  have hsum : ∀ (g : Arc p → Fin p.n) (f : Arc p → ℝ),
      ∑ j ∈ T, ∑ a ∈ Finset.univ.filter (fun a => g a = j), f a =
        ∑ a ∈ Finset.univ.filter (fun a => g a ∈ T), f a := by
    intro g f
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases ha : g a ∈ T
    · rw [Finset.sum_eq_single (g a)]
      · simp [ha]
      · intro b _ hb; simp [Ne.symm hb]
      · intro hn; exact absurd ha hn
    · simp only [ha, if_false]
      apply Finset.sum_eq_zero
      intro b hb
      have : g a ≠ b := fun he => ha (he ▸ hb)
      simp [this]
  have hbal : ∑ j ∈ T, ((∑ a ∈ Finset.univ.filter (fun a : Arc p => head p a = j), v.f a) +
      (if j = root p then v.y else 0)) = ∑ j ∈ T, ((v.x j : ℝ) +
      ∑ a ∈ Finset.univ.filter (fun a : Arc p => tail p a = j), v.f a) :=
    Finset.sum_congr rfl (fun j _ => h.hbalance j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hbal
  have hroot0 : ∑ j ∈ T, (if j = root p then v.y else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    rintro rfl
    exact hroot hj
  rw [hroot0, hsum, hsum] at hbal
  have hle : ∑ a ∈ Finset.univ.filter (fun a : Arc p => head p a ∈ T), v.f a ≤
      ∑ a ∈ Finset.univ.filter (fun a : Arc p => tail p a ∈ T), v.f a := by
    calc _ = ∑ a ∈ Finset.univ.filter (fun a : Arc p => head p a ∈ T ∧ tail p a ∈ T), v.f a := by
          symm
          apply Finset.sum_subset
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.1
          · intro a ha hn
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at ha hn
            have hht : head p a ∈ T := ha
            have htt : tail p a ∉ T := hn hht
            have hxt : v.x (tail p a) = 0 := by
              rcases h.hx_bin (tail p a) with h0 | h1
              · exact h0
              · exfalso
                have hr : Relation.ReflTransGen (Rb p v) (root p) (tail p a) := by
                  by_contra hnr
                  exact htt (by simp [hT, h1, hnr])
                have hhx : v.x (head p a) = 1 := by
                  simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hht
                  exact hht.1
                have : Relation.ReflTransGen (Rb p v) (root p) (head p a) :=
                  hr.tail ⟨h1, hhx, arc_adj p a⟩
                simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hht
                exact hht.2 this
            have := flow_out h a
            rw [hxt] at this
            simp only [Int.cast_zero, mul_zero] at this
            exact le_antisymm this (h.hf_nn a)
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2
          · intro a _ _; exact h.hf_nn a
  have hxT : ∑ j ∈ T, (v.x j : ℝ) = T.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj.1]
  have hpos : (0 : ℝ) < T.card := by
    exact_mod_cast Finset.card_pos.2 ⟨w, hw0T⟩
  linarith

private lemma conn2 {p : Params} {v : Vars p} (h : Feasible p v) {a b : Fin p.n}
    (ha : v.x a = 1) (hb : v.x b = 1) : Relation.ReflTransGen (Rb p v) a b :=
  (rtg_symm (connected h a ha)).trans (connected h b hb)

private lemma bought_nbr {p : Params} {v : Vars p} (h : Feasible p v) {a b : Fin p.n}
    (ha : v.x a = 1) (hb : v.x b = 1) (hab : a ≠ b) : ∃ c, v.x c = 1 ∧ adjR p a c := by
  rcases (conn2 h ha hb).cases_head with he | ⟨c, hc, _⟩
  · exact absurd he hab
  · exact ⟨c, hc.2.1, hc.2.2⟩

private lemma reserve_nbr {p : Params} {v : Vars p} (h : Feasible p v) (r : Fin p.nR) :
    (1 : ℝ) ≤ ∑ e : Fin p.m,
      ((if p.eu e = p.reserve r then (v.x (p.ev e) : ℝ) else 0) +
       (if p.ev e = p.reserve r then (v.x (p.eu e) : ℝ) else 0)) := by
  obtain ⟨r1, r2, hne⟩ := p.hR2
  obtain ⟨r', hr'⟩ : ∃ r' : Fin p.nR, p.reserve r' ≠ p.reserve r := by
    by_cases h1 : p.reserve r1 = p.reserve r
    · exact ⟨r2, fun h2 => hne (h1.trans h2.symm)⟩
    · exact ⟨r1, h1⟩
  obtain ⟨c, hc, e, he⟩ := bought_nbr h (h.hreserve r) (h.hreserve r') hr'.symm
  have hterm : ∀ e' : Fin p.m, (0 : ℝ) ≤
      ((if p.eu e' = p.reserve r then (v.x (p.ev e') : ℝ) else 0) +
       (if p.ev e' = p.reserve r then (v.x (p.eu e') : ℝ) else 0)) := by
    intro e'
    have := x_nn h (p.ev e'); have := x_nn h (p.eu e')
    split_ifs <;> linarith
  refine le_trans ?_ (Finset.single_le_sum (fun e' _ => hterm e') (Finset.mem_univ e))
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1, h2, hc]
    have := x_nn h (p.eu e)
    simp only [Int.cast_one]
    split_ifs <;> linarith
  · rw [if_pos h1, h2, hc]
    have := x_nn h (p.ev e)
    simp only [Int.cast_one]
    split_ifs <;> linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  exact ⟨fun r => reserve_nbr h r, flow_out h, h.harc⟩
