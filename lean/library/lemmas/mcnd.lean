/-
Shared lemmas, MCND. Safety of strong linking: `reduce` turns any feasible flow into one with x[a,k] <= d[k] on every arc; cut-set covers.
Taken from these library proofs (with what they depend on) and compiled together:
  safe/mcnd/mcnd_muse-spark-1.3-contributor_hibou_20261120_222926_sonnet_agent.lean
  safe/mcnd/mcnd_muse-spark-1.3-contributor_kamiche_20261120_222926_sonnet_agent.lean
Copy what you need into your proof, with the definitions it uses; do not import this file.
-/
import Mathlib.Tactic
import EvoCut.Problems.Mcnd

open BigOperators Finset

namespace EvoCut.Mcnd.CutProof

open Classical

def gsum {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x : A → ℝ) (i : V) : ℝ :=
  ∑ a ∈ univ.filter (fun a => tl a = i), x a

lemma gsum_lin {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x l : A → ℝ)
    (δ : ℝ) (i : V) :
    gsum tl (fun a => x a - δ * l a) i = gsum tl x i - δ * gsum tl l i := by
  unfold gsum
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

lemma gsum_add {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x l : A → ℝ)
    (i : V) : gsum tl (fun a => x a + l a) i = gsum tl x i + gsum tl l i := by
  unfold gsum
  rw [Finset.sum_add_distrib]

lemma gsum_ind {A V : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
    (tl : A → V) (b : A) (i : V) :
    gsum tl (fun a => if a = b then (1:ℝ) else 0) i = if tl b = i then 1 else 0 := by
  unfold gsum
  rw [Finset.sum_filter, Finset.sum_eq_single b]
  · simp
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ b) h

lemma gsum_set {A V : Type} [Fintype A] [DecidableEq V] (tl : A → V) (x : A → ℝ)
    (U : Finset V) : ∑ i ∈ U, gsum tl x i = ∑ b, if tl b ∈ U then x b else 0 := by
  unfold gsum
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_ite_eq]

lemma path_flow (p : Params) (x : Fin p.nA → ℝ) (t : Fin p.nN) :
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

lemma reduce (p : Params) (k : Fin p.nK) :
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
lemma net_flow (p : Params) (tl hd : Fin p.nA → Fin p.nN) (z : Fin p.nA → ℝ)
    (hz : ∀ b, 0 ≤ z b) (U : Finset (Fin p.nN)) :
    ∑ i ∈ U, (gsum tl z i - gsum hd z i)
      ≤ ∑ b ∈ univ.filter (fun b => tl b ∈ U ∧ hd b ∉ U), z b := by
  rw [Finset.sum_sub_distrib, gsum_set, gsum_set, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_le_sum (fun b _ => ?_)
  have := hz b
  by_cases h1 : tl b ∈ U <;> by_cases h2 : hd b ∈ U <;> simp [h1, h2, this]

lemma supply_out (p : Params) (k : Fin p.nK) (U : Finset (Fin p.nN))
    (hO : p.O k ∈ U) (hD : p.D k ∉ U) : ∑ i ∈ U, supply p i k = p.d k := by
  have : ∀ i ∈ U, supply p i k = if i = p.O k then p.d k else 0 := by
    intro i hi
    have : i ≠ p.D k := fun h => hD (h ▸ hi)
    simp [supply, this]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  simp [hO]

lemma supply_in (p : Params) (k : Fin p.nK) (U : Finset (Fin p.nN))
    (hO : p.O k ∉ U) (hD : p.D k ∈ U) : ∑ i ∈ U, supply p i k = -p.d k := by
  have : ∀ i ∈ U, supply p i k = if i = p.D k then -p.d k else 0 := by
    intro i hi
    have : i ≠ p.O k := fun h => hO (h ▸ hi)
    simp [supply, this]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  simp [hD]

lemma out_cover (p : Params) (v : Vars p) (z : Fin p.nK → Fin p.nA → ℝ)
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

lemma in_cover (p : Params) (v : Vars p) (z : Fin p.nK → Fin p.nA → ℝ)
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

open Classical

lemma key_take (l : List ℝ) (hs : l.Pairwise (· ≥ ·)) :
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

lemma ysum_card (p : Params) (v : Vars p) (hy : ∀ a, v.y a = 0 ∨ v.y a = 1)
    (S : Finset (Fin p.nA)) : ∑ a ∈ S, (v.y a : ℝ) = ((S.filter (fun a => v.y a = 1)).card : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rcases hy a with h | h <;> simp [h]

lemma usum_filter (p : Params) (v : Vars p) (hy : ∀ a, v.y a = 0 ∨ v.y a = 1)
    (S : Finset (Fin p.nA)) :
    ∑ a ∈ S, p.u a * (v.y a : ℝ) = ∑ a ∈ S.filter (fun a => v.y a = 1), p.u a := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rcases hy a with h | h <;> simp [h]

end EvoCut.Mcnd.CutProof
