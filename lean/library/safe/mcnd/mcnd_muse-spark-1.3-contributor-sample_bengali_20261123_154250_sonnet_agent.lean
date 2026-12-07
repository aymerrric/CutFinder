/- LIBRARY LABELS
name:       mcnd_muse-spark-1.3-contributor-sample_bengali_20261123_154250_sonnet_agent
claim:      safe
problem:    mcnd
python:     mcnd_muse-spark-1.3-contributor-sample_bengali_20261123_154250_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The disaggregated capacity (strong linking) $x_{ij}^k\le \min(u_{ij},d_k)y_{ij}$ is valid for a cost-optimal solution because unit costs are positive so some optimal is cycle-free and then $x_{ij}^k\le d_k$, and $x_{ij}^k>0$ forces $y_{ij}=1$; it is much stronger than the aggregated $ \sum_k x_{ij}^k\le u_{ij}y_{ij}$ on the huge cycle arcs with $u_{ij}=$ total demand where the LP can use $y_{ij}=$...
families:   strong linking x <= d y
labels:     strong linking x <= d y (commodity-level variable upper bound); commodity-specific arc capacity linking x[a,k] <= d[k] * y[a]; flow-demand bounding of arc-commodity flows
techniques: a flow on an arc exceeding d[k] can be rerouted: positive-flow path from head to tail of the arc closes a cycle; cycle cancelling: subtract the minimal ratio multiple of a circulation to remove one positive arc; strong induction on the number of arcs with positive flow; a cut of node set U with no positive arc leaving contradicts flow conservation with supply at most -d at the destination; path_flow lemma: reachability via positive-flow arcs yields a nonnegative unit path flow; closed arc in the model (y=0) forces x=0 through the capacity constraint, so the cut holds trivially; reduced flows are pointwise no larger, so capacity is respected and cost with nonnegative arc costs does not increase; binary y unchanged, so fixed costs and linking constraints are preserved
summary:    The cut says that the flow of commodity k on arc a is at most d[k] times the arc's open indicator y[a] (applied to selected arcs where d[k] < u[a] and a capacity or endpoint condition holds). The proof takes any feasible point and, per commodity, repeatedly cancels circulations formed by an arc with flow above d[k] and a positive-flow path back from its head to its tail, which gives flows bounded by d[k] with the same conservation and no greater cost, then checks the y=0 and y=1 cases to show the cut holds and the objective does not increase.
lines:      222 (proof part 206)
prover:     sonnet agent   source: mcnd_muse-spark-1.3-contributor-sample_bengali_20261123_154250_sonnet_agent   added: 2026-12-04
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  def gsum {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x : A → ℝ) (i : V) : ℝ
  lemma gsum_lin {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x l : A → ℝ)
  lemma gsum_add {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x l : A → ℝ)
  lemma gsum_ind {A V : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
  lemma gsum_set {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x : A → ℝ)
  lemma path_flow (p : Params) (x : Fin p.nA → ℝ) (t : Fin p.nN)
  lemma reduce (p : Params) (k : Fin p.nK)
  theorem cut_safe : formulation.SafeCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Mcnd

open BigOperators Finset

namespace EvoCut.Mcnd.CutProof

/-- Total demand of all commodities, `_totD` in the Python code. -/
noncomputable def totD (p : Params) : ℝ := ∑ k : Fin p.nK, p.d k

/-- The `sel_strong` rows `x[a,k] ≤ d[k] * y[a]`, added for the triples `(a, k)` in the Python set `_S`. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ (a : Fin p.nA) (k : Fin p.nK),
    (p.d k < p.u a ∧ (totD p * 0.5 < p.u a ∨ p.O k = p.tail a ∨ p.D k = p.head a)) →
      v.x a k ≤ p.d k * (v.y a : ℝ)

private def gsum {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x : A → ℝ) (i : V) : ℝ :=
  ∑ a ∈ univ.filter (fun a => tl a = i), x a

private lemma gsum_lin {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x l : A → ℝ)
    (δ : ℝ) (i : V) :
    gsum tl (fun a => x a - δ * l a) i = gsum tl x i - δ * gsum tl l i := by
  unfold gsum
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

private lemma gsum_add {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x l : A → ℝ)
    (i : V) : gsum tl (fun a => x a + l a) i = gsum tl x i + gsum tl l i := by
  unfold gsum
  rw [Finset.sum_add_distrib]

private lemma gsum_ind {A V : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
    (tl : A → V) (b : A) (i : V) :
    gsum tl (fun a => if a = b then (1:ℝ) else 0) i = if tl b = i then 1 else 0 := by
  unfold gsum
  rw [Finset.sum_filter, Finset.sum_eq_single b]
  · simp
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ b) h

private lemma gsum_set {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x : A → ℝ)
    (U : Finset V) : ∑ i ∈ U, gsum tl x i = ∑ b, if tl b ∈ U then x b else 0 := by
  unfold gsum
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_ite_eq]

private lemma path_flow (p : Params) (x : Fin p.nA → ℝ) (t : Fin p.nN) :
    ∀ s, Relation.ReflTransGen
        (fun i j => ∃ b, p.tail b = i ∧ p.head b = j ∧ 0 < x b) t s →
      ∃ l : Fin p.nA → ℝ, (∀ a, 0 ≤ l a) ∧ (∀ a, 0 < l a → 0 < x a) ∧
        ∀ i, gsum p.tail l i - gsum p.head l i
          = (if t = i then 1 else 0) - (if s = i then 1 else 0) := by
  intro s hs
  induction hs with
  | refl => exact ⟨fun _ => 0, fun _ => le_refl _, fun a h => absurd h (lt_irrefl _),
      fun i => by simp [gsum]⟩
  | tail _ hr ih =>
    rename_i m s'
    obtain ⟨b, hb1, hb2, hb3⟩ := hr
    obtain ⟨l, hl0, hlx, hl⟩ := ih
    classical
    refine ⟨fun a => l a + if a = b then 1 else 0, fun a => ?_, fun a ha => ?_, fun i => ?_⟩
    · have := hl0 a; dsimp only; split_ifs <;> linarith
    · dsimp only at ha
      by_cases hab : a = b
      · subst hab; exact hb3
      · rw [if_neg hab, add_zero] at ha; exact hlx a ha
    · rw [gsum_add, gsum_add, gsum_ind, gsum_ind]
      have := hl i
      rw [hb1, hb2]
      linarith

private lemma reduce (p : Params) (k : Fin p.nK) :
    ∀ (n : ℕ) (x : Fin p.nA → ℝ), (univ.filter (fun a => 0 < x a)).card = n →
      (∀ a, 0 ≤ x a) → (∀ i, gsum p.tail x i - gsum p.head x i = supply p i k) →
      ∃ z : Fin p.nA → ℝ, (∀ a, 0 ≤ z a ∧ z a ≤ x a) ∧
        (∀ i, gsum p.tail z i - gsum p.head z i = supply p i k) ∧ ∀ a, z a ≤ p.d k := by
  classical
  have hdpos := p.hd_pos k
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hn hx0 hcons
  by_cases hall : ∀ a, x a ≤ p.d k
  · exact ⟨x, fun a => ⟨hx0 a, le_refl _⟩, hcons, hall⟩
  push_neg at hall
  obtain ⟨a, ha⟩ := hall
  have hreach : Relation.ReflTransGen
      (fun i j => ∃ b, p.tail b = i ∧ p.head b = j ∧ 0 < x b) (p.head a) (p.tail a) := by
    by_contra hno
    obtain ⟨U, hU⟩ : ∃ U : Finset (Fin p.nN), U = univ.filter (fun j => Relation.ReflTransGen
      (fun i j => ∃ b, p.tail b = i ∧ p.head b = j ∧ 0 < x b) (p.head a) j) := ⟨_, rfl⟩
    have hmemU : ∀ j, j ∈ U ↔ Relation.ReflTransGen
      (fun i j => ∃ b, p.tail b = i ∧ p.head b = j ∧ 0 < x b) (p.head a) j := by
      intro j; rw [hU]; simp
    have key : ∑ i ∈ U, (gsum p.tail x i - gsum p.head x i)
        = ∑ b, ((if p.tail b ∈ U then x b else 0) - (if p.head b ∈ U then x b else 0)) := by
      rw [Finset.sum_sub_distrib, gsum_set, gsum_set, Finset.sum_sub_distrib]
    have hle : ∑ b, ((if p.tail b ∈ U then x b else 0) - (if p.head b ∈ U then x b else 0))
        ≤ ∑ b, (if b = a then -x a else 0) := by
      refine Finset.sum_le_sum (fun b _ => ?_)
      by_cases hba : b = a
      · subst hba
        have h1 : p.tail b ∉ U := fun h => hno ((hmemU _).1 h)
        have h2 : p.head b ∈ U := (hmemU _).2 Relation.ReflTransGen.refl
        simp [h1, h2]
      · rw [if_neg hba]
        by_cases h1 : p.tail b ∈ U
        · rcases (hx0 b).lt_or_eq with hpos | hz
          · have h2 : p.head b ∈ U :=
              (hmemU _).2 (Relation.ReflTransGen.tail ((hmemU _).1 h1) ⟨b, rfl, rfl, hpos⟩)
            simp [h1, h2]
          · rw [← hz]; simp
        · have := hx0 b
          simp [h1]
          split_ifs <;> linarith
    rw [Finset.sum_ite_eq' ] at hle
    simp only [Finset.mem_univ, if_true] at hle
    have hsup : -p.d k ≤ ∑ i ∈ U, supply p i k := by
      have h1 : ∑ i ∈ U, (if i = p.D k then -p.d k else 0) ≤ ∑ i ∈ U, supply p i k := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        unfold supply
        split_ifs <;> linarith
      have h2 : -p.d k ≤ ∑ i ∈ U, (if i = p.D k then -p.d k else 0) := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> linarith
      linarith
    have : ∑ i ∈ U, (gsum p.tail x i - gsum p.head x i) = ∑ i ∈ U, supply p i k :=
      Finset.sum_congr rfl (fun i _ => hcons i)
    linarith
  obtain ⟨l, hl0, hlx, hl⟩ := path_flow p x (p.head a) (p.tail a) hreach
  obtain ⟨m, hm⟩ : ∃ m : Fin p.nA → ℝ, m = fun b => l b + if b = a then 1 else 0 := ⟨_, rfl⟩
  have hm0 : ∀ b, 0 ≤ m b := fun b => by
    rw [hm]; have := hl0 b; dsimp only; split_ifs <;> linarith
  have hmx : ∀ b, 0 < m b → 0 < x b := by
    intro b hb
    rw [hm] at hb
    by_cases hba : b = a
    · subst hba; linarith
    · simp only [if_neg hba, add_zero] at hb; exact hlx b hb
  have hma : 1 ≤ m a := by
    rw [hm]; have := hl0 a; simp only [if_true]; linarith
  have hbal : ∀ i, gsum p.tail m i = gsum p.head m i := by
    intro i
    rw [hm, gsum_add, gsum_add, gsum_ind, gsum_ind]
    have := hl i
    have e1 : (if p.tail a = i then (1:ℝ) else 0) = if i = p.tail a then 1 else 0 := by
      simp only [eq_comm]
    have e2 : (if p.head a = i then (1:ℝ) else 0) = if i = p.head a then 1 else 0 := by
      simp only [eq_comm]
    linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin p.nA), S = univ.filter (fun b => 0 < m b) := ⟨_, rfl⟩
  have hSne : S.Nonempty := ⟨a, by rw [hS]; simp; linarith⟩
  obtain ⟨as, has, hmin⟩ := Finset.exists_min_image S (fun b => x b / m b) hSne
  have has' : 0 < m as := by rw [hS] at has; simpa using has
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = x as / m as := ⟨_, rfl⟩
  have hxas := hmx as has'
  have hδpos : 0 < δ := by rw [hδ]; exact div_pos hxas has'
  have hδas : δ * m as = x as := by rw [hδ]; field_simp
  have hδle : ∀ b, δ * m b ≤ x b := by
    intro b
    by_cases hb : b ∈ S
    · have h1 := hmin b hb
      have hb' : 0 < m b := by rw [hS] at hb; simpa using hb
      rw [← hδ, le_div_iff₀ hb'] at h1
      linarith
    · have : m b = 0 := by
        rw [hS] at hb; simp at hb; exact le_antisymm hb (hm0 b)
      rw [this]; simpa using hx0 b
  have hz_nn : ∀ b, 0 ≤ x b - δ * m b := fun b => by linarith [hδle b]
  have hz_cons : ∀ i, gsum p.tail (fun b => x b - δ * m b) i
      - gsum p.head (fun b => x b - δ * m b) i = supply p i k := by
    intro i
    rw [gsum_lin, gsum_lin, hbal i]
    linarith [hcons i]
  have hsub : (univ.filter (fun b => 0 < x b - δ * m b)) ⊂ (univ.filter (fun b => 0 < x b)) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨as, ?_, ?_⟩
      · simp [hxas]
      · simp [hδas]
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have := hδpos.le
      nlinarith [hm0 b]
  obtain ⟨z, hz1, hz2, hz3⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) _ rfl hz_nn hz_cons
  refine ⟨z, fun b => ⟨(hz1 b).1, ?_⟩, hz2, hz3⟩
  have := (hz1 b).2
  have := hm0 b
  nlinarith

theorem cut_safe : formulation.SafeCut Cut := by
  intro p v hv
  have hv' : Feasible p v := hv
  choose z hz1 hz2 hz3 using fun k => reduce p k _ (fun a => v.x a k) rfl
    (fun a => hv'.hx_nn a k) (fun i => hv'.hflow i k)
  refine ⟨⟨fun a k => z k a, v.y⟩, ?_, ?_, ?_⟩
  · refine ⟨fun a k => (hz1 k a).1, hv'.hy_bin, fun i k => hz2 k i, fun a => ?_⟩
    exact le_trans (Finset.sum_le_sum (fun k _ => (hz1 k a).2)) (hv'.hcap a)
  · intro a k _
    show z k a ≤ p.d k * (v.y a : ℝ)
    have hcap : v.x a k ≤ p.u a * (v.y a : ℝ) := le_trans
      (Finset.single_le_sum (f := fun k' => v.x a k') (fun k' _ => hv'.hx_nn a k')
        (Finset.mem_univ k)) (hv'.hcap a)
    rcases hv'.hy_bin a with hy | hy
    · rw [hy] at hcap ⊢
      have := (hz1 k a).2
      simp at hcap ⊢
      linarith
    · rw [hy]
      have := hz3 k a
      simpa using this
  · show obj p ⟨fun a k => z k a, v.y⟩ ≤ obj p v
    unfold obj
    have : ∑ a : Fin p.nA, ∑ k : Fin p.nK, p.c a * z k a
        ≤ ∑ a : Fin p.nA, ∑ k : Fin p.nK, p.c a * v.x a k :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (hz1 k a).2 (p.hc_nn a)))
    show ∑ a : Fin p.nA, ∑ k : Fin p.nK, p.c a * z k a + ∑ a : Fin p.nA, p.f a * (v.y a : ℝ) ≤ _
    linarith

end EvoCut.Mcnd.CutProof
