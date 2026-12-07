/- LIBRARY LABELS
name:       mcnd_muse-spark-1.3-contributor-recall_linotte_20261123_154250_sonnet_agent
claim:      safe
problem:    mcnd
python:     mcnd_muse-spark-1.3-contributor-recall_linotte_20261123_154250_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The textbook disaggregated strong linking x[i,j,k]<=min(u[i,j],d[k])y[i,j] is valid for an optimal solution because aggregated capacity gives x<=u y and, all c>0 so any directed cycle of a commodity can be cancelled for strictly lower cost, some optimum is cycle-free with x<=d[k], hence x<=min(u,d[k])y when y is binary. Restricted to arcs incident to the commodity's own origin and destination it s...
families:   strong linking x <= d y
labels:     strong linking x <= d*y on origin arcs; strong linking x <= d*y on destination arcs; demand-bounded arc-design linking (per-commodity variable upper bound); disaggregated linking inequalities
techniques: flow decomposition: peel positive-flow cycles off a commodity flow by strong induction on the support size; a positive-flow walk backward from a node with positive inflow must cycle in a finite graph (pigeonhole on iterates); subtracting the minimum-ratio multiple of a cycle indicator keeps flow nonnegative, preserves conservation, and strictly shrinks the support; cycle-free commodity flow has zero inflow at its origin and zero outflow at its destination; a single arc flow is at most the node outflow sum (single term of a nonnegative sum); at the origin, outflow minus inflow equals d, and zero inflow gives outflow exactly d, so any origin arc carries at most d; if y a = 0 the capacity constraint forces the flow to zero, and if y a = 1 the bound d * y a = d applies; the cleaned flow is componentwise at most the original, so capacity stays satisfied and the cost does not increase (nonnegative arc costs)
summary:    The cut says that for each commodity k, any arc leaving the origin O k or entering the destination D k with capacity above d k carries at most d k * y a of that commodity's flow. The proof strips flow cycles from each commodity's flow by cycle-cancelling, giving a pointwise smaller flow with the same y that has no inflow at the origin and no outflow at the destination; there, flow conservation caps every origin or destination arc at d k, so the cut holds. The cleaned point is feasible and no costlier, so it is optimal whenever the original is.
lines:      251 (proof part 237)
prover:     sonnet agent   source: mcnd_muse-spark-1.3-contributor-recall_linotte_20261123_154250_sonnet_agent   added: 2026-12-04
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  def gsum {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x : A → ℝ) (i : V) : ℝ
  lemma gsum_ind {A V : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
  lemma le_gsum {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x : A → ℝ)
  lemma gsum_lin {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x l : A → ℝ)
  lemma peel {A V : Type} [Fintype A] [Fintype V] [DecidableEq V] [DecidableEq A]
  lemma per_comm (p : Params) (v : Vars p) (hv : Feasible p v) (k : Fin p.nK)
  theorem cut_safe : formulation.SafeCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Mcnd

open BigOperators Finset

namespace EvoCut.Mcnd.CutProof

/-- The cut: for each commodity k, on arcs leaving O k or entering D k with capacity above d k, x a k ≤ d k * y a. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ k : Fin p.nK, ∀ a : Fin p.nA,
      p.tail a = p.O k → p.u a > p.d k → v.x a k ≤ p.d k * (v.y a : ℝ)) ∧
  (∀ k : Fin p.nK, ∀ a : Fin p.nA,
      p.head a = p.D k → p.u a > p.d k → v.x a k ≤ p.d k * (v.y a : ℝ))

private def gsum {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x : A → ℝ) (i : V) : ℝ :=
  ∑ a ∈ univ.filter (fun a => tl a = i), x a

private lemma gsum_ind {A V : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
    (tl : A → V) (φ : ℕ → A) (m : ℕ) (v : V) :
    gsum tl (fun a => ∑ k ∈ range m, if φ k = a then (1:ℝ) else 0) v
      = ∑ k ∈ range m, if tl (φ k) = v then (1:ℝ) else 0 := by
  unfold gsum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_ite_eq]
  simp

private lemma le_gsum {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x : A → ℝ)
    (hx : ∀ a, 0 ≤ x a) (a : A) (i : V) (h : tl a = i) : x a ≤ gsum tl x i :=
  Finset.single_le_sum (f := x) (fun a _ => hx a) (by simp [h])

private lemma gsum_lin {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x l : A → ℝ)
    (δ : ℝ) (i : V) :
    gsum tl (fun a => x a - δ * l a) i = gsum tl x i - δ * gsum tl l i := by
  unfold gsum
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

private lemma peel {A V : Type} [Fintype A] [Fintype V] [DecidableEq V] [DecidableEq A]
    (tl hd : A → V) (s : V → ℝ) (o : V) (hs : ∀ i, i ≠ o → s i ≤ 0) :
    ∀ (n : ℕ) (x : A → ℝ), (univ.filter (fun a => 0 < x a)).card = n →
      (∀ a, 0 ≤ x a) → (∀ i, gsum tl x i - gsum hd x i = s i) →
      ∃ z : A → ℝ, (∀ a, 0 ≤ z a ∧ z a ≤ x a) ∧
        (∀ i, gsum tl z i - gsum hd z i = s i) ∧ gsum hd z o = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hn hx0 hcons
  by_cases ho : gsum hd x o = 0
  · exact ⟨x, fun a => ⟨hx0 a, le_refl _⟩, hcons, ho⟩
  have hopos : 0 < gsum hd x o :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun a _ => hx0 a)) (Ne.symm ho)
  have hW : ∀ i, 0 < gsum hd x i → ∃ a, hd a = i ∧ 0 < x a := by
    intro i hi
    by_contra hcon
    push_neg at hcon
    have : gsum hd x i ≤ 0 := Finset.sum_nonpos (fun a ha => hcon a (Finset.mem_filter.mp ha).2)
    linarith
  obtain ⟨a0, _, _⟩ := hW o hopos
  have hW' : ∀ i, ∃ a : A, 0 < gsum hd x i → (hd a = i ∧ 0 < x a) := by
    intro i
    by_cases h : 0 < gsum hd x i
    · obtain ⟨a, h1, h2⟩ := hW i h
      exact ⟨a, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨a0, fun h' => absurd h' h⟩
  choose pr hpr using hW'
  obtain ⟨g, hg⟩ : ∃ g : V → V, ∀ i, g i = tl (pr i) := ⟨_, fun _ => rfl⟩
  have hstep : ∀ i, 0 < gsum hd x i → 0 < gsum hd x (g i) := by
    intro i hi
    obtain ⟨h1, h2⟩ := hpr i hi
    have h3 : x (pr i) ≤ gsum tl x (tl (pr i)) := le_gsum tl x hx0 _ _ rfl
    rw [hg]
    by_cases hj : tl (pr i) = o
    · rw [hj]; exact hopos
    · have h4 := hcons (tl (pr i))
      have h5 := hs _ hj
      linarith
  have hiter : ∀ k, 0 < gsum hd x (g^[k] o) := by
    intro k
    induction k with
    | zero => exact hopos
    | succ k ihk => rw [Function.iterate_succ_apply']; exact hstep _ ihk
  have key : ∃ j m, 0 < m ∧ g^[m] j = j ∧ ∀ k, 0 < gsum hd x (g^[k] j) := by
    have pig : ∀ a b, a < b → g^[a] o = g^[b] o →
        ∃ j m, 0 < m ∧ g^[m] j = j ∧ ∀ k, 0 < gsum hd x (g^[k] j) := by
      intro a b hab heq
      refine ⟨g^[a] o, b - a, by omega, ?_, ?_⟩
      · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]; exact heq.symm
      · intro k
        rw [← Function.iterate_add_apply]
        exact hiter _
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => g^[k] o)
    rcases lt_or_gt_of_ne hab with h | h
    · exact pig a b h heq
    · exact pig b a h heq.symm
  obtain ⟨j, m, hm, hgm, hpos⟩ := key
  have hφhd : ∀ k, hd (pr (g^[k] j)) = g^[k] j := fun k => (hpr _ (hpos k)).1
  have hφx : ∀ k, 0 < x (pr (g^[k] j)) := fun k => (hpr _ (hpos k)).2
  have hφtl : ∀ k, tl (pr (g^[k] j)) = g^[k+1] j := by
    intro k
    rw [Function.iterate_succ_apply', hg]
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → A, ∀ k, φ k = pr (g^[k] j) := ⟨_, fun _ => rfl⟩
  have hφhd' : ∀ k, hd (φ k) = g^[k] j := fun k => by rw [hφ]; exact hφhd k
  have hφx' : ∀ k, 0 < x (φ k) := fun k => by rw [hφ]; exact hφx k
  have hφtl' : ∀ k, tl (φ k) = g^[k+1] j := fun k => by rw [hφ]; exact hφtl k
  obtain ⟨l, hl⟩ : ∃ l : A → ℝ, ∀ a, l a = ∑ k ∈ range m, if φ k = a then (1:ℝ) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hl_fun : l = fun a => ∑ k ∈ range m, if φ k = a then (1:ℝ) else 0 := funext hl
  have hl_nn : ∀ a, 0 ≤ l a := fun a => by
    rw [hl]; exact Finset.sum_nonneg (fun k _ => by split_ifs <;> norm_num)
  have hbal : ∀ i, gsum tl l i = gsum hd l i := by
    intro i
    rw [hl_fun, gsum_ind, gsum_ind]
    simp only [hφtl', hφhd']
    have e1 := Finset.sum_range_succ' (fun k => if g^[k] j = i then (1:ℝ) else 0) m
    have e2 := Finset.sum_range_succ (fun k => if g^[k] j = i then (1:ℝ) else 0) m
    simp only [hgm, Function.iterate_zero, id] at e1 e2
    linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset A, S = (range m).image φ := ⟨_, rfl⟩
  have hl_in : ∀ a ∈ S, 1 ≤ l a := by
    intro a ha
    rw [hS, Finset.mem_image] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    rw [hl]
    calc (1:ℝ) = (if φ k = φ k then (1:ℝ) else 0) := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun k' => if φ k' = φ k then (1:ℝ) else 0)
          (fun k' _ => by dsimp only; split_ifs <;> norm_num) hk
  have hl_out : ∀ a, a ∉ S → l a = 0 := by
    intro a ha
    rw [hl]
    apply Finset.sum_eq_zero
    intro k hk
    have : φ k ≠ a := fun h => ha (by rw [hS, Finset.mem_image]; exact ⟨k, hk, h⟩)
    simp [this]
  have hSne : S.Nonempty := by
    rw [hS]; exact ⟨φ 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, rfl⟩⟩
  have hSx : ∀ a ∈ S, 0 < x a := by
    intro a ha
    rw [hS, Finset.mem_image] at ha
    obtain ⟨k, _, rfl⟩ := ha
    exact hφx' k
  obtain ⟨as, has, hmin⟩ := Finset.exists_min_image S (fun a => x a / l a) hSne
  have hlas : 0 < l as := lt_of_lt_of_le one_pos (hl_in as has)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = x as / l as := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; exact div_pos (hSx as has) hlas
  have hδas : δ * l as = x as := by rw [hδ]; field_simp
  have hδle : ∀ a, δ * l a ≤ x a := by
    intro a
    by_cases ha : a ∈ S
    · have h1 := hmin a ha
      have hla : 0 < l a := lt_of_lt_of_le one_pos (hl_in a ha)
      rw [← hδ, le_div_iff₀ hla] at h1
      linarith
    · rw [hl_out a ha]; simpa using hx0 a
  have hz_nn : ∀ a, 0 ≤ x a - δ * l a := fun a => by linarith [hδle a]
  have hz_cons : ∀ i, gsum tl (fun a => x a - δ * l a) i - gsum hd (fun a => x a - δ * l a) i
      = s i := by
    intro i
    rw [gsum_lin, gsum_lin, hbal i]
    linarith [hcons i]
  have hsub : (univ.filter (fun a => 0 < x a - δ * l a)) ⊂ (univ.filter (fun a => 0 < x a)) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨as, ?_, ?_⟩
      · simp [hSx as has]
      · simp [hδas]
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      have := hδpos.le
      nlinarith [hl_nn a]
  obtain ⟨z, hz1, hz2, hz3⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) _ rfl hz_nn hz_cons
  refine ⟨z, fun a => ⟨(hz1 a).1, ?_⟩, hz2, hz3⟩
  have := (hz1 a).2
  have := hl_nn a
  nlinarith

private lemma per_comm (p : Params) (v : Vars p) (hv : Feasible p v) (k : Fin p.nK) :
    ∃ z : Fin p.nA → ℝ, (∀ a, 0 ≤ z a ∧ z a ≤ v.x a k) ∧
      (∀ i, gsum p.tail z i - gsum p.head z i = supply p i k) ∧
      gsum p.head z (p.O k) = 0 ∧ gsum p.tail z (p.D k) = 0 := by
  have hd := p.hd_pos k
  have hOD := p.hOD k
  obtain ⟨z1, h1, h2, h3⟩ := peel p.tail p.head (fun i => supply p i k) (p.O k)
    (fun i hi => by
      show supply p i k ≤ 0
      unfold supply
      rw [if_neg hi]
      split_ifs <;> linarith)
    _ (fun a => v.x a k) rfl (fun a => hv.hx_nn a k) (fun i => hv.hflow i k)
  obtain ⟨z2, h4, h5, h6⟩ := peel p.head p.tail (fun i => - supply p i k) (p.D k)
    (fun i hi => by
      show - supply p i k ≤ 0
      unfold supply
      split_ifs with h h' <;> first | linarith | exact absurd h' hi)
    _ z1 rfl (fun a => (h1 a).1) (fun i => by linarith [h2 i])
  refine ⟨z2, fun a => ⟨(h4 a).1, le_trans (h4 a).2 (h1 a).2⟩, fun i => by linarith [h5 i], ?_, h6⟩
  have : gsum p.head z2 (p.O k) ≤ gsum p.head z1 (p.O k) :=
    Finset.sum_le_sum (fun a _ => (h4 a).2)
  have h7 : 0 ≤ gsum p.head z2 (p.O k) := Finset.sum_nonneg (fun a _ => (h4 a).1)
  linarith

theorem cut_safe : formulation.SafeCut Cut := by
  intro p v hv
  have hv' : Feasible p v := hv
  choose z hz1 hz2 hz3 hz4 using per_comm p v hv'
  refine ⟨⟨fun a k => z k a, v.y⟩, ?_, ?_, ?_⟩
  · refine ⟨fun a k => (hz1 k a).1, hv'.hy_bin, fun i k => hz2 k i, fun a => ?_⟩
    exact le_trans (Finset.sum_le_sum (fun k _ => (hz1 k a).2)) (hv'.hcap a)
  · constructor
    · intro k a ht hu
      show z k a ≤ p.d k * (v.y a : ℝ)
      have hnn := fun a => (hz1 k a).1
      have hcap : v.x a k ≤ p.u a * (v.y a : ℝ) := le_trans
        (Finset.single_le_sum (f := fun k' => v.x a k') (fun k' _ => hv'.hx_nn a k')
          (Finset.mem_univ k)) (hv'.hcap a)
      rcases hv'.hy_bin a with hy | hy
      · rw [hy] at hcap ⊢
        have := (hz1 k a).2
        simp at hcap ⊢
        linarith
      · rw [hy]
        have h1 := le_gsum p.tail (z k) hnn a (p.O k) ht
        have h2 := hz2 k (p.O k)
        have h3 := hz3 k
        have h4 : supply p (p.O k) k = p.d k := by simp [supply]
        simp
        linarith
    · intro k a ht hu
      show z k a ≤ p.d k * (v.y a : ℝ)
      have hnn := fun a => (hz1 k a).1
      have hcap : v.x a k ≤ p.u a * (v.y a : ℝ) := le_trans
        (Finset.single_le_sum (f := fun k' => v.x a k') (fun k' _ => hv'.hx_nn a k')
          (Finset.mem_univ k)) (hv'.hcap a)
      rcases hv'.hy_bin a with hy | hy
      · rw [hy] at hcap ⊢
        have := (hz1 k a).2
        simp at hcap ⊢
        linarith
      · rw [hy]
        have h1 := le_gsum p.head (z k) hnn a (p.D k) ht
        have h2 := hz2 k (p.D k)
        have h3 := hz4 k
        have h4 : supply p (p.D k) k = -p.d k := by simp [supply, (p.hOD k).symm]
        simp
        linarith
  · show obj p ⟨fun a k => z k a, v.y⟩ ≤ obj p v
    unfold obj
    have : ∑ a : Fin p.nA, ∑ k : Fin p.nK, p.c a * z k a
        ≤ ∑ a : Fin p.nA, ∑ k : Fin p.nK, p.c a * v.x a k :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (hz1 k a).2 (p.hc_nn a)))
    show ∑ a : Fin p.nA, ∑ k : Fin p.nK, p.c a * z k a + ∑ a : Fin p.nA, p.f a * (v.y a : ℝ) ≤ _
    linarith
