/- LIBRARY LABELS
name:       mcnd_muse-spark-1.3-contributor_hibou_20261120_222926_sonnet_agent
claim:      safe
problem:    mcnd
python:     mcnd_muse-spark-1.3-contributor_hibou_20261120_222926_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Intersection of the two parents keeps their common valid core and drops duplicated bloat: rounded cut covers sum y>=k on singletons and all pairs where open capacity must cover Dout/Din, per-arc origin/destination knapsacks sum_H x<=B_H y, per-commodity strong linking x<=d[k]y, and full disaggregation on huge-capacity backbone arcs. If y=0 capacity forces all x=0, if y=1 a cost-positive optimum ca...
families:   minimum number of open arcs; cut-set capacity cover; strong linking x <= d y; bundle linking
labels:     node-set cut-set cover (rounded capacity cover on outgoing arcs of a node); node-set cut-set cover (rounded capacity cover on incoming arcs of a node); pair-of-nodes cut-set cover on outgoing/incoming arcs; strong linking x <= d y (single commodity); bundle linking sum x <= Bc y (origin/destination bundle); origin/destination bundle linking x <= sumO y, x <= sumD y
techniques: flow decomposition: cancel positive-flow cycles/paths to cap each commodity's arc flow at its demand d_k; reduce lemma by strong induction on the support size, subtracting delta times a path-plus-arc circulation; path_flow: reachability along positive-flow arcs yields a unit path flow with given divergence; net flow out of a node set is at most flow on arcs leaving the set; supply summed over a node set equals d_k when the origin is inside and destination outside (and -d_k for the reverse); cut-set demand cover: sum of demands of commodities crossing a cut is at most sum of u*y over crossing arcs; binary y: sum of y over S equals the card of the open-arc subset, so the minimal count needCnt (top-t capacities cover demand) is at most the number of open arcs; the reduced flow z stays feasible (z <= x, capacity respected) so the cut holds at the modified point, giving an optimal point that satisfies the cut
summary:    The cut combines rounded cardinality cover constraints on arcs leaving or entering single nodes and node pairs, strong linking x_ak <= d_k y_a, and per-arc bundle linking rows sum x <= Bc*y, all valid at some optimal point. The proof replaces each commodity's flow by a decomposed flow bounded by d_k through cycle/path cancellation, then shows the cut-set demand is covered by the open arcs' capacities, so the number of open arcs is at least the minimal needed count.
lines:      462 (proof part 360)
prover:     sonnet agent   source: mcnd_muse-spark-1.3-contributor_hibou_20261120_222926_sonnet_agent   added: 2026-12-04
lemmas:
  def gsum {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x : A → ℝ) (i : V) : ℝ
  lemma gsum_lin {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x l : A → ℝ)
  lemma gsum_add {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x l : A → ℝ)
  lemma gsum_ind {A V : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
  lemma gsum_set {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x : A → ℝ)
  lemma path_flow (p : Params) (x : Fin p.nA → ℝ) (t : Fin p.nN)
  lemma reduce (p : Params) (k : Fin p.nK)
  lemma net_flow (p : Params) (tl hd : Fin p.nA → Fin p.nN) (z : Fin p.nA → ℝ)
  lemma supply_out (p : Params) (k : Fin p.nK) (U : Finset (Fin p.nN))
  lemma supply_in (p : Params) (k : Fin p.nK) (U : Finset (Fin p.nN))
  lemma out_cover (p : Params) (v : Vars p) (z : Fin p.nK → Fin p.nA → ℝ)
  lemma in_cover (p : Params) (v : Vars p) (z : Fin p.nK → Fin p.nA → ℝ)
  lemma card_cover (p : Params) (v : Vars p) (hy : ∀ a, v.y a = 0 ∨ v.y a = 1)
  theorem cut_safe : formulation.SafeCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Mcnd

open BigOperators Finset

namespace EvoCut.Mcnd.CutProof

open Classical

/-- Total demand of the commodities originating at node `w`. -/
noncomputable def sumO (p : Params) (w : Fin p.nN) : ℝ :=
  ∑ k ∈ univ.filter (fun k : Fin p.nK => p.O k = w), p.d k

/-- Total demand of the commodities with destination node `w`. -/
noncomputable def sumD (p : Params) (w : Fin p.nN) : ℝ :=
  ∑ k ∈ univ.filter (fun k : Fin p.nK => p.D k = w), p.d k

/-- Total demand of all commodities. -/
noncomputable def totD (p : Params) : ℝ := ∑ k : Fin p.nK, p.d k

/-- Largest sum of the capacities of `t` arcs of `S` (the sum of the `t` largest). -/
noncomputable def topSum (p : Params) (S : Finset (Fin p.nA)) (t : ℕ) : ℝ :=
  sSup ((fun T : Finset (Fin p.nA) => ∑ a ∈ T, p.u a) '' {T | T ⊆ S ∧ T.card = t})

/-- Smallest `t` in `1..|S|` whose `t` largest capacities cover `Dem` (up to 1e-9), else `|S|`. -/
noncomputable def needCnt (p : Params) (S : Finset (Fin p.nA)) (Dem : ℝ) : ℕ :=
  if _h : {t : ℕ | 1 ≤ t ∧ t ≤ S.card ∧ Dem ≤ topSum p S t + 1e-9}.Nonempty then
    sInf {t : ℕ | 1 ≤ t ∧ t ≤ S.card ∧ Dem ≤ topSum p S t + 1e-9}
  else S.card

/-- The rounded cover constraint on arc set `S` with demand `Dem`, added when applicable. -/
noncomputable def cardCut (p : Params) (v : Vars p) (S : Finset (Fin p.nA)) (Dem : ℝ) : Prop :=
  1e-9 < Dem → S.Nonempty →
    (1 ≤ needCnt p S Dem ∧ needCnt p S Dem ≤ S.card →
      ((needCnt p S Dem : ℕ) : ℝ) ≤ ∑ a ∈ S, (v.y a : ℝ))

/-- Commodities whose origin is the tail of arc `a`. -/
noncomputable def Ho (p : Params) (a : Fin p.nA) : Finset (Fin p.nK) :=
  univ.filter (fun k => p.O k = p.tail a)

/-- Commodities whose destination is the head of arc `a`. -/
noncomputable def Hd (p : Params) (a : Fin p.nA) : Finset (Fin p.nK) :=
  univ.filter (fun k => p.D k = p.head a)

/-- The bundle constant `Bc` of arc `a`. -/
noncomputable def Bc (p : Params) (a : Fin p.nA) : ℝ :=
  sumO p (p.tail a) + sumD p (p.head a)
    - ∑ k ∈ (Ho p a).filter (fun k => p.D k = p.head a), p.d k

/-- The constraints added for a non-backbone arc `a`. -/
noncomputable def arcCut (p : Params) (v : Vars p) (a : Fin p.nA) : Prop :=
  ((Ho p a).Nonempty ∨ (Hd p a).Nonempty) →
    ((1e-9 < Bc p a ∧ Bc p a < p.u a - 1e-9 →
        ∑ k ∈ Ho p a ∪ Hd p a, v.x a k ≤ Bc p a * (v.y a : ℝ)) ∧
     (¬ (1e-9 < Bc p a ∧ Bc p a < p.u a - 1e-9) →
        ((1e-9 < sumO p (p.tail a) ∧ sumO p (p.tail a) < p.u a - 1e-9 ∧ (Ho p a).Nonempty →
            ∑ k ∈ Ho p a, v.x a k ≤ sumO p (p.tail a) * (v.y a : ℝ)) ∧
         (1e-9 < sumD p (p.head a) ∧ sumD p (p.head a) < p.u a - 1e-9 ∧ (Hd p a).Nonempty →
            ∑ k ∈ Hd p a, v.x a k ≤ sumD p (p.head a) * (v.y a : ℝ)))) ∧
     (((Ho p a).filter (fun k => p.d k < p.u a - 1e-9)).Nonempty →
        (((((Ho p a).filter (fun k => p.d k < p.u a - 1e-9)).filter
            (fun k => p.u a > 1.5 * p.d k)).Nonempty →
          ∀ k ∈ ((Ho p a).filter (fun k => p.d k < p.u a - 1e-9)).filter
              (fun k => p.u a > 1.5 * p.d k), v.x a k ≤ p.d k * (v.y a : ℝ)) ∧
         ((¬ (((Ho p a).filter (fun k => p.d k < p.u a - 1e-9)).filter
            (fun k => p.u a > 1.5 * p.d k)).Nonempty) →
          ∀ k ∈ (Ho p a).filter (fun k => p.d k < p.u a - 1e-9),
            ((∀ k' ∈ (Ho p a).filter (fun k => p.d k < p.u a - 1e-9), p.d k' ≤ p.d k) ∧
             (∀ k' ∈ (Ho p a).filter (fun k => p.d k < p.u a - 1e-9), k' < k → p.d k' < p.d k)) →
            v.x a k ≤ p.d k * (v.y a : ℝ)))) ∧
     (((Hd p a).filter (fun k => p.d k < p.u a - 1e-9)).Nonempty →
        (((((Hd p a).filter (fun k => p.d k < p.u a - 1e-9)).filter
            (fun k => p.u a > 1.5 * p.d k)).Nonempty →
          ∀ k ∈ ((Hd p a).filter (fun k => p.d k < p.u a - 1e-9)).filter
              (fun k => p.u a > 1.5 * p.d k), v.x a k ≤ p.d k * (v.y a : ℝ)) ∧
         ((¬ (((Hd p a).filter (fun k => p.d k < p.u a - 1e-9)).filter
            (fun k => p.u a > 1.5 * p.d k)).Nonempty) →
          ∀ k ∈ (Hd p a).filter (fun k => p.d k < p.u a - 1e-9),
            ((∀ k' ∈ (Hd p a).filter (fun k => p.d k < p.u a - 1e-9), p.d k' ≤ p.d k) ∧
             (∀ k' ∈ (Hd p a).filter (fun k => p.d k < p.u a - 1e-9), k' < k → p.d k' < p.d k)) →
            v.x a k ≤ p.d k * (v.y a : ℝ)))))

/-- The cut: node and pair cover constraints, backbone linking, and per-arc bundle/linking rows. -/
noncomputable def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ w : Fin p.nN,
      cardCut p v (univ.filter (fun a : Fin p.nA => p.tail a = w ∧ p.head a ≠ w))
        (∑ k ∈ univ.filter (fun k : Fin p.nK => p.O k = w ∧ p.D k ≠ w), p.d k) ∧
      cardCut p v (univ.filter (fun a : Fin p.nA => p.head a = w ∧ p.tail a ≠ w))
        (∑ k ∈ univ.filter (fun k : Fin p.nK => p.D k = w ∧ p.O k ≠ w), p.d k)) ∧
  (∀ s t : Fin p.nN, s < t →
      cardCut p v
        (univ.filter (fun a : Fin p.nA => (p.tail a = s ∨ p.tail a = t) ∧ p.head a ≠ s ∧ p.head a ≠ t))
        (∑ k ∈ univ.filter (fun k : Fin p.nK =>
            (p.O k = s ∨ p.O k = t) ∧ ¬ (p.D k = s ∨ p.D k = t)), p.d k) ∧
      cardCut p v
        (univ.filter (fun a : Fin p.nA => (p.head a = s ∨ p.head a = t) ∧ p.tail a ≠ s ∧ p.tail a ≠ t))
        (∑ k ∈ univ.filter (fun k : Fin p.nK =>
            (p.D k = s ∨ p.D k = t) ∧ ¬ (p.O k = s ∨ p.O k = t)), p.d k)) ∧
  (∀ a : Fin p.nA, totD p - 1e-6 ≤ p.u a →
      ∀ k : Fin p.nK, p.d k < p.u a - 1e-9 → v.x a k ≤ p.d k * (v.y a : ℝ)) ∧
  (∀ a : Fin p.nA, ¬ (totD p - 1e-6 ≤ p.u a) → arcCut p v a)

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

/-- Net flow out of a node set is at most the flow on the arcs leaving the set. -/
private lemma net_flow (p : Params) (tl hd : Fin p.nA → Fin p.nN) (z : Fin p.nA → ℝ)
    (hz : ∀ b, 0 ≤ z b) (U : Finset (Fin p.nN)) :
    ∑ i ∈ U, (gsum tl z i - gsum hd z i)
      ≤ ∑ b ∈ univ.filter (fun b => tl b ∈ U ∧ hd b ∉ U), z b := by
  rw [Finset.sum_sub_distrib, gsum_set, gsum_set, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_le_sum (fun b _ => ?_)
  have := hz b
  by_cases h1 : tl b ∈ U <;> by_cases h2 : hd b ∈ U <;> simp [h1, h2, this]

private lemma supply_out (p : Params) (k : Fin p.nK) (U : Finset (Fin p.nN))
    (hO : p.O k ∈ U) (hD : p.D k ∉ U) : ∑ i ∈ U, supply p i k = p.d k := by
  have : ∀ i ∈ U, supply p i k = if i = p.O k then p.d k else 0 := by
    intro i hi
    have : i ≠ p.D k := fun h => hD (h ▸ hi)
    simp [supply, this]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  simp [hO]

private lemma supply_in (p : Params) (k : Fin p.nK) (U : Finset (Fin p.nN))
    (hO : p.O k ∉ U) (hD : p.D k ∈ U) : ∑ i ∈ U, supply p i k = -p.d k := by
  have : ∀ i ∈ U, supply p i k = if i = p.D k then -p.d k else 0 := by
    intro i hi
    have : i ≠ p.O k := fun h => hO (h ▸ hi)
    simp [supply, this]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  simp [hD]

private lemma out_cover (p : Params) (v : Vars p) (z : Fin p.nK → Fin p.nA → ℝ)
    (hz0 : ∀ k a, 0 ≤ z k a)
    (hz2 : ∀ k i, gsum p.tail (z k) i - gsum p.head (z k) i = supply p i k)
    (hcap : ∀ a, ∑ k, z k a ≤ p.u a * (v.y a : ℝ))
    (U : Finset (Fin p.nN)) (S : Finset (Fin p.nA)) (K' : Finset (Fin p.nK))
    (hS : ∀ b, b ∈ S ↔ p.tail b ∈ U ∧ p.head b ∉ U)
    (hK : ∀ k ∈ K', p.O k ∈ U ∧ p.D k ∉ U) :
    ∑ k ∈ K', p.d k ≤ ∑ b ∈ S, p.u b * (v.y b : ℝ) := by
  have hSe : S = univ.filter (fun b => p.tail b ∈ U ∧ p.head b ∉ U) := by
    ext b; simp [hS b]
  have hk : ∀ k ∈ K', p.d k ≤ ∑ b ∈ S, z k b := by
    intro k hk
    obtain ⟨hO, hD⟩ := hK k hk
    have h1 := net_flow p p.tail p.head (z k) (hz0 k) U
    have h2 : ∑ i ∈ U, (gsum p.tail (z k) i - gsum p.head (z k) i) = p.d k := by
      rw [Finset.sum_congr rfl (fun i _ => hz2 k i)]
      exact supply_out p k U hO hD
    rw [hSe]; linarith
  calc ∑ k ∈ K', p.d k ≤ ∑ k ∈ K', ∑ b ∈ S, z k b := Finset.sum_le_sum hk
    _ = ∑ b ∈ S, ∑ k ∈ K', z k b := Finset.sum_comm
    _ ≤ ∑ b ∈ S, ∑ k, z k b := Finset.sum_le_sum (fun b _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hz0 k b))
    _ ≤ ∑ b ∈ S, p.u b * (v.y b : ℝ) := Finset.sum_le_sum (fun b _ => hcap b)

private lemma in_cover (p : Params) (v : Vars p) (z : Fin p.nK → Fin p.nA → ℝ)
    (hz0 : ∀ k a, 0 ≤ z k a)
    (hz2 : ∀ k i, gsum p.tail (z k) i - gsum p.head (z k) i = supply p i k)
    (hcap : ∀ a, ∑ k, z k a ≤ p.u a * (v.y a : ℝ))
    (U : Finset (Fin p.nN)) (S : Finset (Fin p.nA)) (K' : Finset (Fin p.nK))
    (hS : ∀ b, b ∈ S ↔ p.head b ∈ U ∧ p.tail b ∉ U)
    (hK : ∀ k ∈ K', p.D k ∈ U ∧ p.O k ∉ U) :
    ∑ k ∈ K', p.d k ≤ ∑ b ∈ S, p.u b * (v.y b : ℝ) := by
  have hSe : S = univ.filter (fun b => p.head b ∈ U ∧ p.tail b ∉ U) := by
    ext b; simp [hS b]
  have hk : ∀ k ∈ K', p.d k ≤ ∑ b ∈ S, z k b := by
    intro k hk
    obtain ⟨hD, hO⟩ := hK k hk
    have h1 := net_flow p p.head p.tail (z k) (hz0 k) U
    have h2 : ∑ i ∈ U, (gsum p.head (z k) i - gsum p.tail (z k) i) = p.d k := by
      have : ∀ i ∈ U, gsum p.head (z k) i - gsum p.tail (z k) i = -supply p i k := by
        intro i _; have := hz2 k i; linarith
      rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, supply_in p k U hO hD]
      ring
    rw [hSe]; linarith
  calc ∑ k ∈ K', p.d k ≤ ∑ k ∈ K', ∑ b ∈ S, z k b := Finset.sum_le_sum hk
    _ = ∑ b ∈ S, ∑ k ∈ K', z k b := Finset.sum_comm
    _ ≤ ∑ b ∈ S, ∑ k, z k b := Finset.sum_le_sum (fun b _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hz0 k b))
    _ ≤ ∑ b ∈ S, p.u b * (v.y b : ℝ) := Finset.sum_le_sum (fun b _ => hcap b)

private lemma card_cover (p : Params) (v : Vars p) (hy : ∀ a, v.y a = 0 ∨ v.y a = 1)
    (S : Finset (Fin p.nA)) (Dem : ℝ) (hcov : Dem ≤ ∑ a ∈ S, p.u a * (v.y a : ℝ)) :
    cardCut p v S Dem := by
  intro hD _ ⟨h1, h2⟩
  set T := S.filter (fun a => v.y a = 1) with hT
  have hsy : ∑ a ∈ S, (v.y a : ℝ) = (T.card : ℝ) := by
    rw [hT, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rcases hy a with h | h <;> simp [h]
  have hsu : ∑ a ∈ S, p.u a * (v.y a : ℝ) = ∑ a ∈ T, p.u a := by
    rw [hT, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rcases hy a with h | h <;> simp [h]
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hm1 : 1 ≤ T.card := by
    by_contra hc
    have h0 : T.card = 0 := by omega
    have : T = ∅ := Finset.card_eq_zero.mp h0
    rw [hsu, this] at hcov
    simp at hcov
    linarith
  have hmS : T.card ≤ S.card := Finset.card_le_card hTS
  have htop : ∑ a ∈ T, p.u a ≤ topSum p S T.card := by
    unfold topSum
    apply le_csSup
    · exact ((Set.toFinite _).image _).bddAbove
    · exact ⟨T, ⟨hTS, rfl⟩, rfl⟩
  have hmem : T.card ∈ {t : ℕ | 1 ≤ t ∧ t ≤ S.card ∧ Dem ≤ topSum p S t + 1e-9} :=
    ⟨hm1, hmS, by rw [hsu] at hcov; linarith⟩
  have hle : needCnt p S Dem ≤ T.card := by
    unfold needCnt
    rw [dif_pos ⟨_, hmem⟩]
    exact Nat.sInf_le hmem
  rw [hsy]
  exact_mod_cast hle

theorem cut_safe : formulation.SafeCut Cut := by
  intro p v hv
  have hv' : Feasible p v := hv
  choose z hz1 hz2 hz3 using fun k => reduce p k _ (fun a => v.x a k) rfl
    (fun a => hv'.hx_nn a k) (fun i => hv'.hflow i k)
  have hzd : ∀ k a, z k a ≤ p.d k * (v.y a : ℝ) := by
    intro k a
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
  have hznn : ∀ k a, 0 ≤ z k a := fun k a => (hz1 k a).1
  have hcap' : ∀ a, ∑ k, z k a ≤ p.u a * (v.y a : ℝ) := fun a =>
    le_trans (Finset.sum_le_sum (fun k _ => (hz1 k a).2)) (hv'.hcap a)
  have hs : ∀ (a : Fin p.nA) (S : Finset (Fin p.nK)),
      ∑ k ∈ S, z k a ≤ (∑ k ∈ S, p.d k) * (v.y a : ℝ) := by
    intro a S
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun k _ => hzd k a)
  refine ⟨⟨fun a k => z k a, v.y⟩, ?_, ?_, ?_⟩
  · exact ⟨fun a k => (hz1 k a).1, hv'.hy_bin, fun i k => hz2 k i, hcap'⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro w
      refine ⟨card_cover p _ hv'.hy_bin _ _ ?_, card_cover p _ hv'.hy_bin _ _ ?_⟩
      · exact out_cover p v z hznn hz2 hcap' {w} _ _ (by intro b; simp)
          (by intro k hk; simpa using hk)
      · exact in_cover p v z hznn hz2 hcap' {w} _ _ (by intro b; simp)
          (by intro k hk; simpa using hk)
    · intro s t _
      refine ⟨card_cover p _ hv'.hy_bin _ _ ?_, card_cover p _ hv'.hy_bin _ _ ?_⟩
      · exact out_cover p v z hznn hz2 hcap' {s, t} _ _ (by intro b; simp)
          (by intro k hk; simpa using hk)
      · exact in_cover p v z hznn hz2 hcap' {s, t} _ _ (by intro b; simp)
          (by intro k hk; simpa using hk)
    · intro a _ k _
      exact hzd k a
    · intro a _ _
      refine ⟨fun _ => ?_, fun _ => ⟨fun _ => ?_, fun _ => ?_⟩, fun _ => ⟨fun _ k _ => hzd k a,
        fun _ k _ _ => hzd k a⟩, fun _ => ⟨fun _ k _ => hzd k a, fun _ k _ _ => hzd k a⟩⟩
      · have hinter : Ho p a ∩ Hd p a = (Ho p a).filter (fun k => p.D k = p.head a) := by
          ext k; simp [Ho, Hd]
        have := Finset.sum_union_inter (s₁ := Ho p a) (s₂ := Hd p a) (f := p.d)
        rw [hinter] at this
        have hB : Bc p a = ∑ k ∈ Ho p a ∪ Hd p a, p.d k := by
          unfold Bc sumO sumD
          change _ = _
          have e1 : (univ.filter (fun k : Fin p.nK => p.O k = p.tail a)) = Ho p a := rfl
          have e2 : (univ.filter (fun k : Fin p.nK => p.D k = p.head a)) = Hd p a := rfl
          rw [e1, e2]; linarith
        rw [hB]
        exact hs a _
      · exact hs a _
      · exact hs a _
  · show obj p ⟨fun a k => z k a, v.y⟩ ≤ obj p v
    unfold obj
    have : ∑ a : Fin p.nA, ∑ k : Fin p.nK, p.c a * z k a
        ≤ ∑ a : Fin p.nA, ∑ k : Fin p.nK, p.c a * v.x a k :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (hz1 k a).2 (p.hc_nn a)))
    show ∑ a : Fin p.nA, ∑ k : Fin p.nK, p.c a * z k a + ∑ a : Fin p.nA, p.f a * (v.y a : ℝ) ≤ _
    linarith

end EvoCut.Mcnd.CutProof
