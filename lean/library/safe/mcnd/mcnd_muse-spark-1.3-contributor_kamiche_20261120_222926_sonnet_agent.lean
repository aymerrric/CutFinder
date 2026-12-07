/- LIBRARY LABELS
name:       mcnd_muse-spark-1.3-contributor_kamiche_20261120_222926_sonnet_agent
claim:      safe
problem:    mcnd
python:     mcnd_muse-spark-1.3-contributor_kamiche_20261120_222926_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Intersection keeps the common core of both parents — per-commodity strong links x[o,j,k]<=d[k]y[o,j] and x[i,t,k]<=d[k]y[i,t] when u>d[k] — keeps Parent 1's light aggregated origin/destination cardinality/disjunctive covers and keeps Parent 2's Hamiltonian-cycle transit strengthening, while dropping Parent 1's per-k lifted covers and Parent 2's duplicated per-k >=1 covers and top-5 transit arcs. A...
families:   cut-set capacity cover; strong linking x <= d y; minimum number of open arcs
labels:     origin/destination cut-set capacity cover (aggregated node cut); knapsack cover on outgoing/incoming arcs of a node; strong linking x <= d*y per commodity; single huge-capacity arc cover (sum y >= 1); cut-set inequalities on node sets; Hamiltonian huge-capacity arc strong linking
techniques: flow decomposition: cancel positive-flow cycles/paths so each arc carries at most the commodity demand (reduce lemma by strong induction on support size); path flow construction along positive-flow arcs via reflexive-transitive closure; reachability contradiction via cut-set: net outflow of a node set bounds flow on crossing arcs; net flow out of a node set U is at most the flow on arcs leaving U; supply sum over U equals d_k when origin in U and destination outside (and -d_k for the reverse); summing per-commodity cut flows and bounding by arc capacity times y gives sum d_k <= sum u_a y_a; sorted capacities: sum of any m arcs' capacities is at most the sum of the m largest (multiset take lemma); minimum-ratio step: subtract the largest multiple of a cycle/path to remove one support arc, giving a better/equivalent point
summary:    The cut states that for each origin (and destination) node, the opening variables y of outgoing (incoming) arcs must have enough total capacity to carry the aggregated demand of commodities starting (ending) there, using cover inequalities with huge-capacity arcs, plus strong links x_{a,k} <= d_k y_a on arcs touching a commodity's endpoints or in a huge-capacity set H. The proof takes an optimal solution, decomposes each commodity's flow to remove cycles so every arc flow is at most d_k (keeping feasibility and cost), then derives the cover inequalities from cut-set flow conservation, capacity
lines:      586 (proof part 507)
prover:     sonnet agent   source: mcnd_muse-spark-1.3-contributor_kamiche_20261120_222926_sonnet_agent   added: 2026-12-04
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
  lemma key_take (l : List ℝ) (hs : l.Pairwise (· ≥ ·))
  lemma sum_le_caps (p : Params) (S T : Finset (Fin p.nA)) (hTS : T ⊆ S)
  lemma need_le (p : Params) (S T : Finset (Fin p.nA)) (hTS : T ⊆ S) (D : ℝ)
  lemma ysum_card (p : Params) (v : Vars p) (hy : ∀ a, v.y a = 0 ∨ v.y a = 1)
  lemma usum_filter (p : Params) (v : Vars p) (hy : ∀ a, v.y a = 0 ∨ v.y a = 1)
  lemma huge_zero (p : Params) (v : Vars p) (hy : ∀ a, v.y a = 0 ∨ v.y a = 1)
  lemma agg_of_cover (p : Params) (v : Vars p) (hy : ∀ a, v.y a = 0 ∨ v.y a = 1)
  theorem cut_safe : formulation.SafeCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Mcnd

open BigOperators Finset

namespace EvoCut.Mcnd.CutProof

open Classical

/-- Tolerance `eps = 1e-9` used by the Python code. -/
noncomputable def cutEps : ℝ := 1 / 1000000000

/-- Total demand of all commodities. -/
noncomputable def cutTotal (p : Params) : ℝ := ∑ k : Fin p.nK, p.d k

/-- Largest demand (0 if there is no commodity). -/
noncomputable def cutMaxd (p : Params) : ℝ :=
  if h : (Finset.univ : Finset (Fin p.nK)).Nonempty then Finset.univ.sup' h p.d else 0

/-- First candidate set: arcs with capacity at least the total demand (if total > eps). -/
noncomputable def cutH1 (p : Params) : Finset (Fin p.nA) :=
  Finset.univ.filter (fun a => cutTotal p ≤ p.u a + 1 / 1000000 ∧ cutEps < cutTotal p)

/-- Second candidate set: arcs with capacity greater than 3 * maxd + 1e-9. -/
noncomputable def cutH2 (p : Params) : Finset (Fin p.nA) :=
  Finset.univ.filter (fun a => 3 * cutMaxd p + cutEps < p.u a)

/-- The `nN` arcs of largest capacity (stable sort, ties broken by arc index). -/
noncomputable def cutH3 (p : Params) : Finset (Fin p.nA) :=
  Finset.univ.filter (fun a =>
    (Finset.univ.filter (fun b => p.u a < p.u b ∨ (p.u a = p.u b ∧ b < a))).card < p.nN)

/-- The set `H` of "Hamiltonian huge-capacity" arcs, as computed in Python. -/
noncomputable def cutH (p : Params) : Finset (Fin p.nA) :=
  if (cutH1 p).card < 2 then (if (cutH2 p).card = 0 then cutH3 p else cutH2 p) else cutH1 p

/-- Capacities of the arcs of `S`, sorted in decreasing order. -/
noncomputable def cutCaps (p : Params) (S : Finset (Fin p.nA)) : List ℝ :=
  ((S.toList).map p.u).mergeSort (fun a b => decide (b ≤ a))

/-- Least number of largest capacities whose sum (plus eps) reaches `D`, default the list length. -/
noncomputable def cutNeed (caps : List ℝ) (D : ℝ) : ℕ :=
  if h : ∃ n, n < caps.length ∧ D ≤ (caps.take (n + 1)).sum + cutEps then Nat.find h + 1
  else caps.length

/-- The aggregated origin/destination cut for the arc set `S` and total demand `Dtot`. -/
noncomputable def cutAgg (p : Params) (v : Vars p) (S : Finset (Fin p.nA)) (Dtot : ℝ) : Prop :=
  S.Nonempty →
    (let huge := S.filter (fun a => Dtot ≤ p.u a + cutEps)
     let small := S.filter (fun a => p.u a + cutEps < Dtot)
     if huge = ∅ then
       (∑ a ∈ S, (v.y a : ℝ)) ≥ (cutNeed (cutCaps p S) Dtot : ℝ)
     else if (∑ a ∈ small, p.u a) + cutEps < Dtot then
       (∑ a ∈ huge, (v.y a : ℝ)) ≥ 1
     else if small.Nonempty then
       (∑ a ∈ small, (v.y a : ℝ)) + (cutNeed (cutCaps p small) Dtot : ℝ) * (∑ a ∈ huge, (v.y a : ℝ))
         ≥ (cutNeed (cutCaps p small) Dtot : ℝ)
     else (∑ a ∈ huge, (v.y a : ℝ)) ≥ 1)

/-- The cut: aggregated origin/destination covers and per-commodity strong links. -/
noncomputable def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ o : Fin p.nN,
    (∃ k, cutEps < p.d k ∧ p.O k ≠ p.D k ∧ p.O k = o) →
      cutAgg p v (Finset.univ.filter (fun a => p.tail a = o))
        (∑ k ∈ Finset.univ.filter (fun k => cutEps < p.d k ∧ p.O k ≠ p.D k ∧ p.O k = o), p.d k)) ∧
  (∀ t : Fin p.nN,
    (∃ k, cutEps < p.d k ∧ p.O k ≠ p.D k ∧ p.D k = t) →
      cutAgg p v (Finset.univ.filter (fun a => p.head a = t))
        (∑ k ∈ Finset.univ.filter (fun k => cutEps < p.d k ∧ p.O k ≠ p.D k ∧ p.D k = t), p.d k)) ∧
  (∀ k : Fin p.nK, cutEps < p.d k → p.O k ≠ p.D k →
    (∀ a : Fin p.nA, p.tail a = p.O k → p.d k + cutEps < p.u a →
        v.x a k ≤ p.d k * (v.y a : ℝ)) ∧
    (∀ a : Fin p.nA, p.head a = p.D k → p.d k + cutEps < p.u a →
        v.x a k ≤ p.d k * (v.y a : ℝ)) ∧
    (∀ a ∈ cutH p, ¬ (p.tail a = p.O k ∨ p.head a = p.D k) →
        ¬ (p.head a = p.O k ∨ p.tail a = p.D k) →
        p.d k + cutEps < p.u a →
        v.x a k ≤ p.d k * (v.y a : ℝ)))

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

private lemma key_take (l : List ℝ) (hs : l.Pairwise (· ≥ ·)) :
    ∀ (m : Multiset ℝ) (k : ℕ), m ≤ (l : Multiset ℝ) → Multiset.card m = k →
      m.sum ≤ (l.take k).sum := by
  induction l with
  | nil =>
    intro m k hm hk
    have : m = 0 := by simpa using hm
    subst this
    simp at hk
    subst hk
    simp
  | cons a t ih =>
    intro m k hm hk
    rw [List.pairwise_cons] at hs
    cases k with
    | zero =>
      have : m = 0 := Multiset.card_eq_zero.mp hk
      subst this
      simp
    | succ k' =>
      by_cases ha : a ∈ m
      · obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem ha
        have hm' : m' ≤ (t : Multiset ℝ) := by
          have : a ::ₘ m' ≤ a ::ₘ (t : Multiset ℝ) := hm
          exact (Multiset.cons_le_cons_iff a).mp this
        have hk' : Multiset.card m' = k' := by simpa using hk
        have := ih hs.2 m' k' hm' hk'
        simp only [List.take_succ_cons, List.sum_cons, Multiset.sum_cons]
        linarith
      · have hmt : m ≤ (t : Multiset ℝ) := (Multiset.le_cons_of_notMem ha).mp hm
        have hpos : 0 < Multiset.card m := by omega
        obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
        have hbt : b ∈ t := by
          have := Multiset.mem_of_le hmt hb
          simpa using this
        have hba : b ≤ a := hs.1 b hbt
        obtain ⟨m', hm'eq⟩ := Multiset.exists_cons_of_mem hb
        have hm'le : m' ≤ (t : Multiset ℝ) := by
          refine le_trans ?_ hmt
          rw [hm'eq]
          exact Multiset.le_cons_self _ _
        have hk' : Multiset.card m' = k' := by
          rw [hm'eq] at hk; simpa using hk
        have := ih hs.2 m' k' hm'le hk'
        rw [hm'eq]
        simp only [List.take_succ_cons, List.sum_cons, Multiset.sum_cons]
        linarith

private lemma sum_le_caps (p : Params) (S T : Finset (Fin p.nA)) (hTS : T ⊆ S) :
    ∑ a ∈ T, p.u a ≤ ((cutCaps p S).take T.card).sum := by
  have hperm : (cutCaps p S).Perm ((S.toList).map p.u) := by
    unfold cutCaps
    exact List.mergeSort_perm _ _
  have hsorted : (cutCaps p S).Pairwise (· ≥ ·) := by
    unfold cutCaps
    have := List.pairwise_mergeSort (le := fun a b : ℝ => decide (b ≤ a))
      (fun a b c hab hbc => by simp at *; exact le_trans hbc hab)
      (fun a b => by simp; exact le_total _ _) ((S.toList).map p.u)
    simpa using this
  have hmle : T.val.map p.u ≤ ((cutCaps p S : List ℝ) : Multiset ℝ) := by
    rw [Multiset.coe_eq_coe.mpr hperm, ← Multiset.map_coe, Finset.coe_toList]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr hTS)
  have := key_take (cutCaps p S) hsorted (T.val.map p.u) T.card hmle (by simp)
  simpa using this

private lemma need_le (p : Params) (S T : Finset (Fin p.nA)) (hTS : T ⊆ S) (D : ℝ)
    (hD : 0 < D) (hcov : D ≤ ∑ a ∈ T, p.u a) :
    cutNeed (cutCaps p S) D ≤ T.card := by
  have hm1 : 1 ≤ T.card := by
    by_contra hc
    have : T = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [this] at hcov
    simp at hcov
    linarith
  have hlen : (cutCaps p S).length = S.card := by
    unfold cutCaps
    rw [List.length_mergeSort]
    simp
  have hmS : T.card ≤ S.card := Finset.card_le_card hTS
  have hb := sum_le_caps p S T hTS
  have hex : ∃ n, n < (cutCaps p S).length ∧
      D ≤ ((cutCaps p S).take (n + 1)).sum + cutEps := by
    refine ⟨T.card - 1, by omega, ?_⟩
    have : T.card - 1 + 1 = T.card := by omega
    rw [this]
    have : (0:ℝ) ≤ cutEps := by unfold cutEps; norm_num
    linarith
  unfold cutNeed
  rw [dif_pos hex]
  have := Nat.find_min' hex (m := T.card - 1) (by
    refine ⟨by omega, ?_⟩
    have : T.card - 1 + 1 = T.card := by omega
    rw [this]
    have : (0:ℝ) ≤ cutEps := by unfold cutEps; norm_num
    linarith)
  omega

private lemma ysum_card (p : Params) (v : Vars p) (hy : ∀ a, v.y a = 0 ∨ v.y a = 1)
    (S : Finset (Fin p.nA)) : ∑ a ∈ S, (v.y a : ℝ) = ((S.filter (fun a => v.y a = 1)).card : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rcases hy a with h | h <;> simp [h]

private lemma usum_filter (p : Params) (v : Vars p) (hy : ∀ a, v.y a = 0 ∨ v.y a = 1)
    (S : Finset (Fin p.nA)) :
    ∑ a ∈ S, p.u a * (v.y a : ℝ) = ∑ a ∈ S.filter (fun a => v.y a = 1), p.u a := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rcases hy a with h | h <;> simp [h]

private lemma huge_zero (p : Params) (v : Vars p) (hy : ∀ a, v.y a = 0 ∨ v.y a = 1)
    (H : Finset (Fin p.nA)) (h : ∑ a ∈ H, (v.y a : ℝ) < 1) : ∀ a ∈ H, v.y a = 0 := by
  intro a ha
  rcases hy a with h0 | h1
  · exact h0
  · exfalso
    have : (v.y a : ℝ) ≤ ∑ a ∈ H, (v.y a : ℝ) :=
      Finset.single_le_sum (f := fun a => (v.y a : ℝ)) (fun b _ => by
        rcases hy b with h | h <;> simp [h]) ha
    rw [h1] at this
    norm_num at this
    linarith

private lemma agg_of_cover (p : Params) (v : Vars p) (hy : ∀ a, v.y a = 0 ∨ v.y a = 1)
    (S : Finset (Fin p.nA)) (D : ℝ) (hD : 0 < D) (hcov : D ≤ ∑ a ∈ S, p.u a * (v.y a : ℝ)) :
    cutAgg p v S D := by
  intro _
  have hynn : ∀ a, (0:ℝ) ≤ (v.y a : ℝ) := fun a => by rcases hy a with h | h <;> simp [h]
  have hyle : ∀ a, (v.y a : ℝ) ≤ 1 := fun a => by rcases hy a with h | h <;> simp [h]
  have hsplit : ∑ a ∈ S, p.u a * (v.y a : ℝ)
      = ∑ a ∈ S.filter (fun a => D ≤ p.u a + cutEps), p.u a * (v.y a : ℝ)
        + ∑ a ∈ S.filter (fun a => p.u a + cutEps < D), p.u a * (v.y a : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun a => D ≤ p.u a + cutEps)]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp
  have hnn : ∀ a, 0 ≤ p.u a * (v.y a : ℝ) := fun a => mul_nonneg (p.hu_nn a) (hynn a)
  have heps : (0:ℝ) ≤ cutEps := by unfold cutEps; norm_num
  dsimp only
  split_ifs with h1 h2 h3
  · -- no huge arc
    have hT : S.filter (fun a => v.y a = 1) ⊆ S := Finset.filter_subset _ _
    have := need_le p S _ hT D hD (by rw [← usum_filter p v hy]; exact hcov)
    rw [ysum_card p v hy]
    exact_mod_cast this
  · -- small arcs cannot cover
    by_contra hlt
    push_neg at hlt
    have hz := huge_zero p v hy _ hlt
    have e1 : ∑ a ∈ S.filter (fun a => D ≤ p.u a + cutEps), p.u a * (v.y a : ℝ) = 0 :=
      Finset.sum_eq_zero (fun a ha => by simp [hz a ha])
    have e2 : ∑ a ∈ S.filter (fun a => p.u a + cutEps < D), p.u a * (v.y a : ℝ)
        ≤ ∑ a ∈ S.filter (fun a => p.u a + cutEps < D), p.u a :=
      Finset.sum_le_sum (fun a _ => by
        have := p.hu_nn a; have := hyle a
        nlinarith [hynn a])
    linarith
  · -- small nonempty
    by_cases hH : 1 ≤ ∑ a ∈ S.filter (fun a => D ≤ p.u a + cutEps), (v.y a : ℝ)
    · have hs : 0 ≤ ∑ a ∈ S.filter (fun a => p.u a + cutEps < D), (v.y a : ℝ) :=
        Finset.sum_nonneg (fun a _ => hynn a)
      have hc : (0:ℝ) ≤ (cutNeed (cutCaps p (S.filter (fun a => p.u a + cutEps < D))) D : ℕ) :=
        Nat.cast_nonneg _
      nlinarith
    · push_neg at hH
      have hz := huge_zero p v hy _ hH
      have e1 : ∑ a ∈ S.filter (fun a => D ≤ p.u a + cutEps), p.u a * (v.y a : ℝ) = 0 :=
        Finset.sum_eq_zero (fun a ha => by simp [hz a ha])
      have hcov' : D ≤ ∑ a ∈ S.filter (fun a => p.u a + cutEps < D), p.u a * (v.y a : ℝ) := by
        linarith
      have hT : (S.filter (fun a => p.u a + cutEps < D)).filter (fun a => v.y a = 1) ⊆
          S.filter (fun a => p.u a + cutEps < D) := Finset.filter_subset _ _
      have := need_le p _ _ hT D hD (by rw [← usum_filter p v hy]; exact hcov')
      have e3 : ∑ a ∈ S.filter (fun a => D ≤ p.u a + cutEps), (v.y a : ℝ) = 0 :=
        Finset.sum_eq_zero (fun a ha => by simp [hz a ha])
      rw [e3, mul_zero, add_zero, ysum_card p v hy]
      exact_mod_cast this
  · -- small empty
    by_contra hlt
    push_neg at hlt
    have hz := huge_zero p v hy _ hlt
    have e1 : ∑ a ∈ S.filter (fun a => D ≤ p.u a + cutEps), p.u a * (v.y a : ℝ) = 0 :=
      Finset.sum_eq_zero (fun a ha => by simp [hz a ha])
    have hne : ¬ (S.filter (fun a => p.u a + cutEps < D)).Nonempty := h3
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hsplit
    simp at hsplit
    linarith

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
  refine ⟨⟨fun a k => z k a, v.y⟩, ?_, ?_, ?_⟩
  · exact ⟨fun a k => (hz1 k a).1, hv'.hy_bin, fun i k => hz2 k i, hcap'⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro o ⟨k0, hk0, hne, hk0o⟩
      refine agg_of_cover p v hv'.hy_bin _ _ ?_ ?_
      · exact Finset.sum_pos (fun k _ => p.hd_pos k) ⟨k0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0, hne, hk0o⟩⟩
      · refine out_cover p v z hznn hz2 hcap' {o} _ _ ?_ ?_
        · intro b
          have := p.hloop b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; exact ⟨h, by rw [h] at this; exact fun h2 => this h2.symm⟩
          · exact fun h => h.1
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨by simp [hk.2.2], by
            simp only [Finset.mem_singleton]; exact fun h => hk.2.1 (hk.2.2.trans h.symm)⟩
    · intro t ⟨k0, hk0, hne, hk0t⟩
      refine agg_of_cover p v hv'.hy_bin _ _ ?_ ?_
      · exact Finset.sum_pos (fun k _ => p.hd_pos k) ⟨k0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0, hne, hk0t⟩⟩
      · refine in_cover p v z hznn hz2 hcap' {t} _ _ ?_ ?_
        · intro b
          have := p.hloop b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; exact ⟨h, by rw [h] at this; exact this⟩
          · exact fun h => h.1
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨by simp [hk.2.2], by
            simp only [Finset.mem_singleton]; exact fun h => hk.2.1 (h.trans hk.2.2.symm)⟩
    · intro k _ _
      exact ⟨fun a _ _ => hzd k a, fun a _ _ => hzd k a, fun a _ _ _ _ => hzd k a⟩
  · show obj p ⟨fun a k => z k a, v.y⟩ ≤ obj p v
    unfold obj
    have : ∑ a : Fin p.nA, ∑ k : Fin p.nK, p.c a * z k a
        ≤ ∑ a : Fin p.nA, ∑ k : Fin p.nK, p.c a * v.x a k :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (hz1 k a).2 (p.hc_nn a)))
    show ∑ a : Fin p.nA, ∑ k : Fin p.nK, p.c a * z k a + ∑ a : Fin p.nA, p.f a * (v.y a : ℝ) ≤ _
    linarith

end EvoCut.Mcnd.CutProof
