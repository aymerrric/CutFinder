/- LIBRARY LABELS
name:       mcnd_qwen3-coder-30b-sample_ombrette_20261123_200155_sonnet_agent
claim:      safe
problem:    mcnd
python:     mcnd_qwen3-coder-30b-sample_ombrette_20261123_200155_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The proposed cut is a valid inequality that strengthens the formulation by enforcing that if an arc is used to carry flow for any commodity, it must be open. This is captured by the constraint sum_k x[i,j,k] <= M * y[i,j] where M is a large enough constant (e.g., sum of all demands). This cut helps Gurobi quickly eliminate fractional solutions where arcs are marked as closed but still carry flow, ...
families:   bundle linking; strong linking x <= d y
labels:     aggregated arc capacity bound (total flow <= total demand times design variable); big-M linking of flow to design variables with tight M; strong linking x <= y (aggregated over commodities); valid inequality for multicommodity capacitated network design
techniques: pick a flow minimizing total flow among those dominated by the given point (compactness of a box intersected with closed flow-conservation constraints, extreme value theorem); per-commodity exchange argument: replacing one commodity's flow with a smaller feasible one keeps the point in the set and lowers total flow, so each commodity's flow is already minimal; a minimal-total-flow single-commodity flow has no positive-flow cycle through an arc, otherwise a circulation can be subtracted to reduce the flow; path of positive-flow arcs yields an integer circulation (induction on reflexive-transitive reachability); subtract a small multiple of the circulation using a finite minimum of f b / h b to keep nonnegativity; if the tail of an arc is not reachable from its head via positive-flow arcs, the flow across the cut of the reachable set is at most the demand (divergence sum over the set equals net supply); sum of divergences over a node set equals flow entering minus flow leaving the set, via fiber-sum swap; when y=0 capacity forces zero flow, and when y=1 each commodity's flow per arc is at most its demand, so summing gives total demand; the reduced point has no greater cost since costs are nonnegative
summary:    The cut says that for each arc the total flow of all commodities is at most the sum of all demands times the arc's binary design variable. The proof takes a feasible point and replaces its flow by a flow of minimal total amount below it, shows via a no-positive-cycle and cut-flow argument that each commodity's flow on any arc is at most its demand, then bounds the sum, checking that the modified point is feasible and has cost no greater than the original.
lines:      289 (proof part 275)
prover:     sonnet agent   source: mcnd_qwen3-coder-30b-sample_ombrette_20261123_200155_sonnet_agent   added: 2026-12-04
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  def div' (tail head : A → N) (g : A → ℝ) (i : N) : ℝ
  lemma sum_single (φ : A → N) (i : N) (b : A)
  lemma path_circ (tail head : A → N) (f : A → ℝ) (t : N) {j : N}
  lemma sum_fib (φ : A → N) (R : N → Prop) [DecidablePred R] (g : A → ℝ)
  lemma core (tail head : A → N) (f : A → ℝ) (O D : N) (d : ℝ) (hd : 0 < d) (hOD : O ≠ D)
  lemma outflow_eq (p : Params) (z : Fin p.nA → Fin p.nK → ℝ) (y : Fin p.nA → ℤ)
  theorem cut_safe : formulation.SafeCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Mcnd

open BigOperators Finset

namespace EvoCut.Mcnd.CutProof

/-- Sum of all demands, as computed in Python by `sum(m._d.values())`. -/
noncomputable def totalDemand (p : Params) : ℝ := ∑ k : Fin p.nK, p.d k

/-- For every arc, the total flow over all commodities is at most `M * y`, with `M` the sum of demands. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ a : Fin p.nA, ∑ k : Fin p.nK, v.x a k ≤ totalDemand p * (v.y a : ℝ)

section core

variable {N A : Type} [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq A]

private def div' (tail head : A → N) (g : A → ℝ) (i : N) : ℝ :=
  ∑ b ∈ univ.filter (fun b => tail b = i), g b - ∑ b ∈ univ.filter (fun b => head b = i), g b

private lemma sum_single (φ : A → N) (i : N) (b : A) :
    ∑ b' ∈ univ.filter (fun b' => φ b' = i), (((if b' = b then 1 else 0 : ℕ)) : ℝ)
      = if i = φ b then 1 else 0 := by
  rw [Finset.sum_filter, Finset.sum_eq_single b]
  · by_cases e : φ b = i
    · subst e; simp
    · have : ¬ i = φ b := fun h => e h.symm
      simp [e, this]
  · intro b' _ hb'; simp [hb']
  · intro h; exact absurd (Finset.mem_univ b) h

private lemma path_circ (tail head : A → N) (f : A → ℝ) (t : N) {j : N}
    (hj : Relation.ReflTransGen (fun i j => ∃ b, tail b = i ∧ head b = j ∧ 0 < f b) t j) :
    ∃ h : A → ℕ, (∀ b, 0 < h b → 0 < f b) ∧
      ∀ i, div' tail head (fun b => (h b : ℝ)) i
        = (if i = t then 1 else 0) - (if i = j then 1 else 0) := by
  induction hj with
  | refl => exact ⟨fun _ => 0, by simp, by intro i; simp [div']⟩
  | tail _ hstep ih =>
    rename_i j' j
    obtain ⟨h, hsupp, hdiv⟩ := ih
    obtain ⟨b, hb1, hb2, hb3⟩ := hstep
    refine ⟨fun b' => h b' + if b' = b then 1 else 0, ?_, ?_⟩
    · intro b' hb'
      by_cases e : b' = b
      · subst e; exact hb3
      · apply hsupp; simpa [e] using hb'
    · intro i
      have := hdiv i
      simp only [div'] at this ⊢
      simp only [Nat.cast_add, Finset.sum_add_distrib, sum_single]
      rw [hb1, hb2]
      linarith

private lemma sum_fib (φ : A → N) (R : N → Prop) [DecidablePred R] (g : A → ℝ) :
    ∑ i, (if R i then ∑ b ∈ univ.filter (fun b => φ b = i), g b else 0)
      = ∑ b, if R (φ b) then g b else 0 := by
  have : ∀ i, (if R i then ∑ b ∈ univ.filter (fun b => φ b = i), g b else 0)
      = ∑ b, if φ b = i then (if R i then g b else 0) else 0 := by
    intro i
    rw [Finset.sum_filter]
    split_ifs <;> simp
  simp only [this]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp

private lemma core (tail head : A → N) (f : A → ℝ) (O D : N) (d : ℝ) (hd : 0 < d) (hOD : O ≠ D)
    (hf : ∀ b, 0 ≤ f b)
    (hflow : ∀ i, div' tail head f i = if i = O then d else if i = D then -d else 0)
    (hmin : ∀ g : A → ℝ, (∀ b, 0 ≤ g b ∧ g b ≤ f b) →
      (∀ i, div' tail head g i = if i = O then d else if i = D then -d else 0) →
      ∑ b, f b ≤ ∑ b, g b)
    (a : A) : f a ≤ d := by
  classical
  by_contra hlt
  push_neg at hlt
  let R : N → Prop := fun i =>
    Relation.ReflTransGen (fun i j => ∃ b, tail b = i ∧ head b = j ∧ 0 < f b) (head a) i
  by_cases hs : R (tail a)
  · exfalso
    obtain ⟨h, hsupp, hdiv⟩ := path_circ tail head f (head a) hs
    let h2 : A → ℕ := fun b => h b + if b = a then 1 else 0
    have h2supp : ∀ b, 0 < h2 b → 0 < f b := by
      intro b hb
      by_cases e : b = a
      · subst e; linarith
      · apply hsupp; simpa [h2, e] using hb
    have h2div : ∀ i, div' tail head (fun b => (h2 b : ℝ)) i = 0 := by
      intro i
      have := hdiv i
      simp only [div', h2] at this ⊢
      simp only [Nat.cast_add, Finset.sum_add_distrib, sum_single]
      linarith
    have h2a : 1 ≤ h2 a := by simp [h2]
    have hex : ∀ s : Finset A, ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ s, ε * (h2 b : ℝ) ≤ f b := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_pos, by simp⟩
      | insert b s hb ih =>
        obtain ⟨ε, hε, hεs⟩ := ih
        by_cases h0 : h2 b = 0
        · refine ⟨ε, hε, ?_⟩
          intro b' hb'
          rcases Finset.mem_insert.mp hb' with e | e
          · subst e; simp [h0, hf]
          · exact hεs b' e
        · have hpos : (0 : ℝ) < h2 b := by exact_mod_cast Nat.pos_of_ne_zero h0
          have hfb : 0 < f b := h2supp b (Nat.pos_of_ne_zero h0)
          refine ⟨min ε (f b / h2 b), lt_min hε (div_pos hfb hpos), ?_⟩
          intro b' hb'
          rcases Finset.mem_insert.mp hb' with e | e
          · subst e
            calc min ε (f b' / h2 b') * h2 b' ≤ (f b' / h2 b') * h2 b' :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
              _ = f b' := by field_simp
          · calc min ε (f b / h2 b) * h2 b' ≤ ε * h2 b' :=
                  mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
              _ ≤ f b' := hεs b' e
    obtain ⟨ε, hε, hεb⟩ := hex univ
    have hmin' := hmin (fun b => f b - ε * (h2 b : ℝ))
      (by
        intro b
        have := hεb b (Finset.mem_univ b)
        have : 0 ≤ ε * (h2 b : ℝ) := by positivity
        constructor <;> linarith [hεb b (Finset.mem_univ b)])
      (by
        intro i
        rw [← hflow i]
        have := h2div i
        simp only [div'] at this ⊢
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have := congrArg (fun r => ε * r) this
        simp only [mul_sub, mul_zero] at this
        linarith)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hmin'
    have : (1 : ℝ) ≤ ∑ b, (h2 b : ℝ) :=
      le_trans (by have : (1 : ℝ) ≤ (h2 a : ℝ) := by exact_mod_cast h2a
                   exact this)
        (Finset.single_le_sum (f := fun b => (h2 b : ℝ)) (fun b _ => Nat.cast_nonneg _)
          (Finset.mem_univ a))
    nlinarith
  · -- the flow into the set R reachable from `head a` is at most d
    have hclos : ∀ b, R (tail b) → 0 < f b → R (head b) := fun b h1 h2 =>
      Relation.ReflTransGen.tail h1 ⟨b, rfl, rfl, h2⟩
    have hdiv_eq : ∀ i, (if R i then div' tail head f i else 0)
        = (if R i then ∑ b ∈ univ.filter (fun b => tail b = i), f b else 0)
          - (if R i then ∑ b ∈ univ.filter (fun b => head b = i), f b else 0) := by
      intro i; unfold div'; split_ifs <;> simp
    have h1 : ∑ i, (if R i then div' tail head f i else 0)
        = ∑ b, ((if R (tail b) then f b else 0) - (if R (head b) then f b else 0)) := by
      simp only [hdiv_eq, Finset.sum_sub_distrib, sum_fib tail R f, sum_fib head R f]
    have h2 : ∀ b, ((if R (tail b) then f b else 0) - (if R (head b) then f b else 0))
        = -(if R (head b) ∧ ¬ R (tail b) then f b else 0) := by
      intro b
      by_cases ht : R (tail b)
      · by_cases hh : R (head b)
        · simp [ht, hh]
        · have : f b = 0 := by
            by_contra hne
            exact hh (hclos b ht (lt_of_le_of_ne (hf b) (Ne.symm hne)))
          simp [ht, hh, this]
      · simp [ht]
    have h3 : ∑ i, (if R i then div' tail head f i else 0)
        = (if R O then d else 0) + (if R D then -d else 0) := by
      have : ∀ i, (if R i then div' tail head f i else 0)
          = (if i = O then (if R i then d else 0) else 0)
            + (if i = D then (if R i then -d else 0) else 0) := by
        intro i
        rw [hflow i]
        by_cases e3 : R i
        · rcases eq_or_ne i O with rfl | e1
          · simp [hOD, e3]
          · rcases eq_or_ne i D with rfl | e2
            · simp [hOD.symm, e3]
            · simp [e1, e2, e3]
        · simp [e3]
      simp only [this, Finset.sum_add_distrib]
      simp
    have h4 : -d ≤ ∑ i, (if R i then div' tail head f i else 0) := by
      rw [h3]; split_ifs <;> linarith
    rw [h1] at h4
    simp only [h2, Finset.sum_neg_distrib] at h4
    have hr : R (head a) := Relation.ReflTransGen.refl
    have key : (if R (head a) ∧ ¬ R (tail a) then f a else 0) = f a := if_pos ⟨hr, hs⟩
    have h5 : f a ≤ ∑ b, (if R (head b) ∧ ¬ R (tail b) then f b else 0) := by
      calc f a = (if R (head a) ∧ ¬ R (tail a) then f a else 0) := key.symm
        _ ≤ _ := Finset.single_le_sum
          (f := fun b => if R (head b) ∧ ¬ R (tail b) then f b else 0)
          (fun b _ => by dsimp only; split_ifs <;> simp [hf]) (Finset.mem_univ a)
    linarith

end core

private lemma outflow_eq (p : Params) (z : Fin p.nA → Fin p.nK → ℝ) (y : Fin p.nA → ℤ)
    (i : Fin p.nN) (k : Fin p.nK) :
    outflow p ⟨z, y⟩ i k - inflow p ⟨z, y⟩ i k = div' p.tail p.head (fun a => z a k) i := rfl

theorem cut_safe : formulation.SafeCut Cut := by
  intro p v hv
  classical
  let S : Set (Fin p.nA → Fin p.nK → ℝ) :=
    Set.Icc 0 v.x ∩ {z | ∀ i k, outflow p ⟨z, v.y⟩ i k - inflow p ⟨z, v.y⟩ i k = supply p i k}
  have hSc : IsCompact S := by
    apply IsCompact.inter_right isCompact_Icc
    have : {z : Fin p.nA → Fin p.nK → ℝ |
        ∀ i k, outflow p ⟨z, v.y⟩ i k - inflow p ⟨z, v.y⟩ i k = supply p i k}
        = ⋂ i, ⋂ k, {z | outflow p ⟨z, v.y⟩ i k - inflow p ⟨z, v.y⟩ i k = supply p i k} := by
      ext z; simp
    rw [this]
    refine isClosed_iInter fun i => isClosed_iInter fun k => isClosed_eq ?_ continuous_const
    unfold outflow inflow
    fun_prop
  have hvS : v.x ∈ S := ⟨⟨fun a k => hv.hx_nn a k, le_refl _⟩, hv.hflow⟩
  obtain ⟨z, hzS, hzmin⟩ := hSc.exists_isMinOn ⟨v.x, hvS⟩
    (f := fun z => ∑ a, ∑ k, z a k) (by fun_prop)
  obtain ⟨⟨hz0, hzle⟩, hzflow⟩ := hzS
  have hz0' : ∀ a k, 0 ≤ z a k := fun a k => hz0 a k
  have hzle' : ∀ a k, z a k ≤ v.x a k := fun a k => hzle a k
  -- the bound on each commodity
  have hbound : ∀ a k, z a k ≤ p.d k := by
    intro a k
    refine core p.tail p.head (fun a => z a k) (p.O k) (p.D k) (p.d k) (p.hd_pos k) (p.hOD k)
      (fun b => hz0' b k) ?_ ?_ a
    · intro i
      rw [← outflow_eq p z v.y i k, hzflow i k]
      simp [supply]
    · intro g hg hgflow
      let z' : Fin p.nA → Fin p.nK → ℝ := fun a k' => z a k' + if k' = k then (g a - z a k) else 0
      have hz'S : z' ∈ S := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro a k'
          show 0 ≤ z a k' + _
          by_cases e : k' = k
          · subst e; simp [(hg a).1]
          · simp [e, hz0']
        · intro a k'
          show z a k' + _ ≤ _
          by_cases e : k' = k
          · subst e; simp; exact le_trans (hg a).2 (hzle' a k')
          · simp [e, hzle']
        · intro i k'
          by_cases e : k' = k
          · subst e
            have := hgflow i
            simp only [supply]
            rw [← this]
            simp only [outflow, inflow, z']
            simpa [div', supply] using (hgflow i)
          · rw [← hzflow i k']
            simp [outflow, inflow, z', e]
      have := hzmin hz'S
      simp only [Set.mem_setOf_eq] at this
      have hs : ∀ a, ∑ k', z' a k' = ∑ k', z a k' + (g a - z a k) := by
        intro a
        simp [z', Finset.sum_add_distrib]
      simp only [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
      linarith
  refine ⟨⟨z, v.y⟩, ⟨hz0', hv.hy_bin, hzflow, ?_⟩, ?_, ?_⟩
  · intro a
    exact le_trans (Finset.sum_le_sum fun k _ => hzle' a k) (hv.hcap a)
  · intro a
    rcases hv.hy_bin a with h0 | h1
    · have hc := hv.hcap a
      rw [h0] at hc
      simp only [Int.cast_zero, mul_zero] at hc
      have : ∑ k, z a k ≤ 0 :=
        le_trans (Finset.sum_le_sum fun k _ => hzle' a k) hc
      have h00 : ∑ k, z a k = 0 :=
        le_antisymm this (Finset.sum_nonneg fun k _ => hz0' a k)
      show ∑ k, z a k ≤ _
      rw [h00, h0]
      simp only [Int.cast_zero, mul_zero, le_refl]
    · show ∑ k, z a k ≤ _
      rw [h1]
      simp only [Int.cast_one, mul_one]
      unfold totalDemand
      exact Finset.sum_le_sum fun k _ => hbound a k
  · show obj p ⟨z, v.y⟩ ≤ obj p v
    unfold obj
    have : ∑ a, ∑ k, p.c a * z a k ≤ ∑ a, ∑ k, p.c a * v.x a k :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hzle' a k) (p.hc_nn a)
    show ∑ a, ∑ k, p.c a * z a k + ∑ a, p.f a * (v.y a : ℝ) ≤ _
    linarith

end EvoCut.Mcnd.CutProof
