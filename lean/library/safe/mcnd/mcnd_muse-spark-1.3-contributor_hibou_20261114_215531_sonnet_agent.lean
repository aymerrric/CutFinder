/- LIBRARY LABELS
name:       mcnd_muse-spark-1.3-contributor_hibou_20261114_215531_sonnet_agent
claim:      safe
problem:    mcnd
python:     mcnd_muse-spark-1.3-contributor_hibou_20261114_215531_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Intersection keeps the common star core of both parents and drops the bloat: per-origin outflow and per-destination inflow truncated knapsacks sum min(u,Dem)*y>=Dem are valid by aggregating capacity over the star, and selective origin/destination disaggregation x[a,k]<=d[k]*y[a] with u>=1.5*d[k] is valid because flow out of O[k] is d[k] and into D[k] is d[k] so x<=d[k] when y=1 and x=0 when y=0. P...
families:   cut-set capacity cover; strong linking x <= d y; bundle linking
labels:     origin knapsack (cover) inequalities on outgoing arc capacities; destination knapsack (cover) inequalities on incoming arc capacities; strong linking x_ak <= d_k y_a (origin/destination disaggregation); origin and destination bundle linking inequalities (sum_k x_ak <= Dem * y_a); strong linking on huge-capacity arcs
techniques: flow decomposition: cancel a positive-support cycle/path to reduce each commodity's flow to at most d_k per arc; path_flow: reachability along positive-flow arcs yields a unit path flow supported on the positive support; minimum-ratio step x_a/m_a removes at least one arc from the support, so strong induction on support size terminates; a closed set of nodes reachable from head(a) cannot contain tail(a), by a flow-balance sum over the set contradicting supply; reduced flow z is dominated by x, feasible and has no higher cost since arc costs are nonnegative; binary y case split: y=0 forces z=0 by capacity, y=1 gives z<=d_k; bundle bound sum_k z_ka <= min(u_a, sum d_k) y_a from capacity and strong linking; net outflow at origin node is at least the total origin demand, so summing over incident arcs gives the knapsack
summary:    The cut combines origin/destination knapsack inequalities, strong linking x <= d_k y (including bundle and huge-arc versions) that hold for some optimal point. The proof replaces each commodity's flow by a reduced flow z <= x with z_ak <= d_k via repeated cycle cancellation (induction on support size), keeping y and feasibility with cost no larger, and then verifies every cut family for (z, y) from the binary case split on y and flow balance at origin and destination nodes.
lines:      346 (proof part 279)
prover:     sonnet agent   source: mcnd_muse-spark-1.3-contributor_hibou_20261114_215531_sonnet_agent   added: 2026-12-04
lemmas:
  def gsum {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x : A → ℝ) (i : V) : ℝ
  lemma gsum_lin {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x l : A → ℝ)
  lemma gsum_add {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x l : A → ℝ)
  lemma gsum_ind {A V : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
  lemma gsum_set {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x : A → ℝ)
  lemma path_flow (p : Params) (x : Fin p.nA → ℝ) (t : Fin p.nN)
  lemma reduce (p : Params) (k : Fin p.nK)
  lemma bund (p : Params) (v : Vars p) (hv : Feasible p v) (z : Fin p.nK → Fin p.nA → ℝ)
  theorem cut_safe : formulation.SafeCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Mcnd

open BigOperators Finset

namespace EvoCut.Mcnd.CutProof

/-- The tolerance `1e-9` used by the Python code. -/
noncomputable def cutEps : ℝ := 1 / 1000000000

/-- `DemO s`: total demand of the commodities whose origin is `s`. -/
noncomputable def DemO (p : Params) (s : Fin p.nN) : ℝ :=
  ∑ k ∈ univ.filter (fun k => p.O k = s), p.d k

/-- `DemI t`: total demand of the commodities with destination `t` (and origin ≠ destination). -/
noncomputable def DemI (p : Params) (t : Fin p.nN) : ℝ :=
  ∑ k ∈ univ.filter (fun k => p.O k ≠ p.D k ∧ p.D k = t), p.d k

/-- Total demand of all commodities. -/
noncomputable def totalDem (p : Params) : ℝ := ∑ k : Fin p.nK, p.d k

open Classical in
/-- Arcs with capacity at least `0.8 * totalDem` (before truncation to 12). -/
noncomputable def hugeAll (p : Params) : Finset (Fin p.nA) :=
  univ.filter (fun a => p.u a ≥ 4 / 5 * totalDem p - cutEps)

open Classical in
/-- Rank of an arc among the huge arcs when sorted (stably) by cost. -/
noncomputable def hugeRank (p : Params) (a : Fin p.nA) : ℕ :=
  ((hugeAll p).filter (fun b => p.c b < p.c a ∨ (p.c b = p.c a ∧ b < a))).card

/-- The arc belongs to the list `Huge` (all huge arcs, or the 12 cheapest if there are more than 12). -/
noncomputable def inHuge (p : Params) (a : Fin p.nA) : Prop :=
  a ∈ hugeAll p ∧ ((hugeAll p).card ≤ 12 ∨ hugeRank p a < 12)

open Classical in
/-- The cut: every constraint added by the Python code. -/
noncomputable def Cut (p : Params) (v : Vars p) : Prop :=
  -- origin knapsacks
  (∀ s : Fin p.nN, (∃ k, p.O k = s) → DemO p s > cutEps → (∃ e, p.tail e = s) →
    ∑ e ∈ univ.filter (fun e => p.tail e = s), min (p.u e) (DemO p s) * (v.y e : ℝ) ≥ DemO p s) ∧
  -- destination knapsacks
  (∀ t : Fin p.nN, (∃ k, p.O k ≠ p.D k ∧ p.D k = t) → DemI p t > cutEps → (∃ e, p.head e = t) →
    ∑ e ∈ univ.filter (fun e => p.head e = t), min (p.u e) (DemI p t) * (v.y e : ℝ) ≥ DemI p t) ∧
  -- origin / destination disaggregation
  (∀ k : Fin p.nK, p.d k > cutEps →
    (∀ e, p.tail e = p.O k → p.u e > p.d k + cutEps → p.u e ≥ 3 / 2 * p.d k - cutEps →
      v.x e k ≤ p.d k * (v.y e : ℝ)) ∧
    (p.D k ≠ p.O k → ∀ e, p.head e = p.D k → p.u e > p.d k + cutEps → p.u e ≥ 3 / 2 * p.d k - cutEps →
      v.x e k ≤ p.d k * (v.y e : ℝ))) ∧
  -- origin bundles
  (∀ s : Fin p.nN, (∃ k, p.O k = s) → DemO p s > cutEps →
    ∀ e, p.tail e = s → p.u e > DemO p s + cutEps →
      (∃ k, p.O k = s ∧ p.u e < 3 / 2 * p.d k - cutEps) →
      ∑ k ∈ univ.filter (fun k => p.O k = s), v.x e k ≤ DemO p s * (v.y e : ℝ)) ∧
  -- destination bundles
  (∀ t : Fin p.nN, (∃ k, p.O k ≠ p.D k ∧ p.D k = t) → DemI p t > cutEps →
    ∀ e, p.head e = t → p.u e > DemI p t + cutEps →
      (∃ k, (p.O k ≠ p.D k ∧ p.D k = t) ∧ p.u e < 3 / 2 * p.d k - cutEps) →
      ∑ k ∈ univ.filter (fun k => p.O k ≠ p.D k ∧ p.D k = t), v.x e k ≤ DemI p t * (v.y e : ℝ)) ∧
  -- huge arcs
  (∀ a : Fin p.nA, inHuge p a → ∀ k : Fin p.nK,
    ¬ (p.u a ≤ p.d k + cutEps) →
    ¬ (p.tail a = p.O k ∧ p.u a ≥ 3 / 2 * p.d k - cutEps) →
    ¬ (p.head a = p.D k ∧ p.O k ≠ p.D k ∧ p.u a ≥ 3 / 2 * p.d k - cutEps) →
    v.x a k ≤ p.d k * (v.y a : ℝ))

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

private lemma bund (p : Params) (v : Vars p) (hv : Feasible p v) (z : Fin p.nK → Fin p.nA → ℝ)
    (hz1 : ∀ k a, 0 ≤ z k a ∧ z k a ≤ v.x a k) (hzd : ∀ k a, z k a ≤ p.d k * (v.y a : ℝ))
    (S : Finset (Fin p.nK)) (a : Fin p.nA) :
    ∑ k ∈ S, z k a ≤ min (p.u a) (∑ k ∈ S, p.d k) * (v.y a : ℝ) := by
  rcases hv.hy_bin a with hy | hy
  · rw [hy]
    simp only [Int.cast_zero, mul_zero]
    refine le_trans (Finset.sum_le_sum (fun k _ => hzd k a)) ?_
    simp [hy]
  · rw [hy]
    simp only [Int.cast_one, mul_one]
    apply le_min
    · have h1 : ∑ k ∈ S, z k a ≤ ∑ k : Fin p.nK, z k a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => (hz1 k a).1)
      have h2 : ∑ k : Fin p.nK, z k a ≤ ∑ k : Fin p.nK, v.x a k :=
        Finset.sum_le_sum (fun k _ => (hz1 k a).2)
      have h3 := hv.hcap a
      rw [hy] at h3
      simp only [Int.cast_one, mul_one] at h3
      linarith
    · refine le_trans (Finset.sum_le_sum (fun k _ => hzd k a)) ?_
      simp [hy]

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
  have hb := bund p v hv' z hz1 hzd
  have hznn : ∀ k a, 0 ≤ z k a := fun k a => (hz1 k a).1
  refine ⟨⟨fun a k => z k a, v.y⟩, ?_, ?_, ?_⟩
  · refine ⟨fun a k => (hz1 k a).1, hv'.hy_bin, fun i k => hz2 k i, fun a => ?_⟩
    exact le_trans (Finset.sum_le_sum (fun k _ => (hz1 k a).2)) (hv'.hcap a)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s _ _ _
      dsimp only
      have hk : ∀ k ∈ univ.filter (fun k => p.O k = s), p.d k ≤ gsum p.tail (z k) s := by
        intro k hk
        have hks : p.O k = s := (Finset.mem_filter.mp hk).2
        have h1 := hz2 k s
        have h2 : supply p s k = p.d k := by simp [supply, hks]
        have h3 : 0 ≤ gsum p.head (z k) s := Finset.sum_nonneg (fun a _ => hznn k a)
        linarith
      calc DemO p s = ∑ k ∈ univ.filter (fun k => p.O k = s), p.d k := rfl
        _ ≤ ∑ k ∈ univ.filter (fun k => p.O k = s), gsum p.tail (z k) s := Finset.sum_le_sum hk
        _ = ∑ e ∈ univ.filter (fun e => p.tail e = s), ∑ k ∈ univ.filter (fun k => p.O k = s), z k e := by
            unfold gsum; rw [Finset.sum_comm]
        _ ≤ _ := Finset.sum_le_sum (fun e _ => hb _ e)
    · intro t _ _ _
      dsimp only
      have hk : ∀ k ∈ univ.filter (fun k => p.O k ≠ p.D k ∧ p.D k = t),
          p.d k ≤ gsum p.head (z k) t := by
        intro k hk
        obtain ⟨hne, hkt⟩ := (Finset.mem_filter.mp hk).2
        have h1 := hz2 k t
        have h2 : supply p t k = -p.d k := by
          have : t ≠ p.O k := fun h => hne (by rw [← h, hkt])
          simp [supply, this, hkt]
        have h3 : 0 ≤ gsum p.tail (z k) t := Finset.sum_nonneg (fun a _ => hznn k a)
        linarith
      calc DemI p t = ∑ k ∈ univ.filter (fun k => p.O k ≠ p.D k ∧ p.D k = t), p.d k := rfl
        _ ≤ ∑ k ∈ univ.filter (fun k => p.O k ≠ p.D k ∧ p.D k = t), gsum p.head (z k) t :=
            Finset.sum_le_sum hk
        _ = ∑ e ∈ univ.filter (fun e => p.head e = t),
              ∑ k ∈ univ.filter (fun k => p.O k ≠ p.D k ∧ p.D k = t), z k e := by
            unfold gsum; rw [Finset.sum_comm]
        _ ≤ _ := Finset.sum_le_sum (fun e _ => hb _ e)
    · intro k _
      exact ⟨fun e _ _ _ => hzd k e, fun _ e _ _ _ => hzd k e⟩
    · intro s _ _ e _ _ _
      dsimp only
      refine le_trans (hb _ e) ?_
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by
        rcases hv'.hy_bin e with h | h <;> simp [h])
    · intro t _ _ e _ _ _
      dsimp only
      refine le_trans (hb _ e) ?_
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by
        rcases hv'.hy_bin e with h | h <;> simp [h])
    · intro a _ k _ _ _
      exact hzd k a
  · show obj p ⟨fun a k => z k a, v.y⟩ ≤ obj p v
    unfold obj
    have : ∑ a : Fin p.nA, ∑ k : Fin p.nK, p.c a * z k a
        ≤ ∑ a : Fin p.nA, ∑ k : Fin p.nK, p.c a * v.x a k :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (hz1 k a).2 (p.hc_nn a)))
    show ∑ a : Fin p.nA, ∑ k : Fin p.nK, p.c a * z k a + ∑ a : Fin p.nA, p.f a * (v.y a : ℝ) ≤ _
    linarith

end EvoCut.Mcnd.CutProof
