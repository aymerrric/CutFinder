/- LIBRARY LABELS
name:       mcnd_qwen3-coder-30b-recall_rouloul_20261123_200156_sonnet_agent
claim:      valid
problem:    mcnd
python:     mcnd_qwen3-coder-30b-recall_rouloul_20261123_200156_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Enough open arcs out of every origin: the flow leaving node s is at least the total demand of the commodities that start at s, and only open arcs carry flow, so at least q_s arcs leaving s are open, q_s being the smallest q whose q largest capacities out of s sum to that supply: sum_j y[s, j] >= q_s. Valid for every feasible solution; the LP opens fractions of arcs, which this integer count forbid...
families:   minimum number of open arcs
labels:     minimum number of open arcs leaving an origin node; cardinality cut on outgoing arcs by capacity cover; origin node cut-set cardinality inequality; capacity-based lower bound on sum of design variables y
techniques: flow conservation at an origin node gives outflow at least the commodity demand; summing outflow over commodities at origin s covers total origin supply; arc capacity linking x <= u*y restricts flow to open arcs; binary y sum equals the cardinality of the set of open arcs; capacity of any n arcs leaving s is at most the sum of the n largest capacities; greedy sorted-prefix bound via multiset induction (key_take); at least one arc must be open since supply is positive; minimality of Nat.find gives originQ at most number of open arcs
summary:    For every node that originates some commodity, the number of open arcs leaving it must be at least the smallest n such that the n largest outgoing capacities cover the total origin demand. The proof shows flow out of s covers the supply, bounds it by the capacities of open outgoing arcs, which is at most the sum of the largest T.card capacities, so T.card satisfies the Nat.find predicate and the minimal n is at most T.card.
lines:      169 (proof part 140)
prover:     sonnet agent   source: mcnd_qwen3-coder-30b-recall_rouloul_20261123_200156_sonnet_agent   added: 2026-12-04
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma key_take (l : List ℝ) (hs : l.Pairwise (· ≥ ·))
  lemma caps_sorted (p : Params) (s : Fin p.nN) : (originCaps p s).Pairwise (· ≥ ·)
  lemma caps_mset (p : Params) (s : Fin p.nN)
  lemma sum_le_caps (p : Params) (s : Fin p.nN) (T : Finset (Fin p.nA))
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Mcnd

open BigOperators Finset

namespace EvoCut.Mcnd.CutProof

open Classical in
/-- Capacities of the arcs leaving node `s`, sorted in decreasing order. -/
noncomputable def originCaps (p : Params) (s : Fin p.nN) : List ℝ :=
  List.mergeSort ((List.finRange p.nA).filter (fun a => decide (p.tail a = s))|>.map p.u)
    (le := fun a b => decide (b ≤ a))

/-- Total demand of the commodities whose origin is `s`. -/
noncomputable def originSupply (p : Params) (s : Fin p.nN) : ℝ :=
  ∑ k ∈ univ.filter (fun k => p.O k = s), p.d k

open Classical in
/-- Smallest `n ≥ 1` whose `n` largest capacities out of `s` cover the supply, else the number of arcs. -/
noncomputable def originQ (p : Params) (s : Fin p.nN) : ℕ :=
  if h : ∃ n : ℕ, 1 ≤ n ∧ n ≤ (originCaps p s).length ∧
      originSupply p s ≤ ((originCaps p s).take n).sum
  then Nat.find h else (originCaps p s).length

/-- For every node `s` that is the origin of some commodity, at least `originQ p s` arcs leaving `s` are open. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ s : Fin p.nN, (∃ k, p.O k = s) →
    (originQ p s : ℝ) ≤ ∑ a ∈ univ.filter (fun a => p.tail a = s), (v.y a : ℝ)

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

private lemma caps_sorted (p : Params) (s : Fin p.nN) : (originCaps p s).Pairwise (· ≥ ·) := by
  classical
  unfold originCaps
  have := List.pairwise_mergeSort (le := fun a b : ℝ => decide (b ≤ a))
    (fun a b c hab hbc => by simp at *; exact le_trans hbc hab)
    (fun a b => by simp; exact le_total _ _)
    (((List.finRange p.nA).filter (fun a => decide (p.tail a = s))).map p.u)
  simpa using this

private lemma caps_mset (p : Params) (s : Fin p.nN) :
    ((originCaps p s : List ℝ) : Multiset ℝ) =
      ((univ.filter (fun a => p.tail a = s)).val.map p.u) := by
  classical
  unfold originCaps
  rw [Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)]
  simp only [Finset.filter_val, Multiset.map_coe]
  have hu : (univ : Finset (Fin p.nA)).val = ((List.finRange p.nA : List (Fin p.nA)) : Multiset (Fin p.nA)) := by
    rfl
  rw [hu, Multiset.filter_coe, Multiset.map_coe]

private lemma sum_le_caps (p : Params) (s : Fin p.nN) (T : Finset (Fin p.nA))
    (hT : ∀ a ∈ T, p.tail a = s) :
    ∑ a ∈ T, p.u a ≤ ((originCaps p s).take T.card).sum := by
  classical
  have hmle : T.val.map p.u ≤ ((originCaps p s : List ℝ) : Multiset ℝ) := by
    rw [caps_mset]
    refine Multiset.map_le_map (Finset.val_le_iff.mpr ?_)
    intro a ha
    simp [hT a ha]
  exact key_take _ (caps_sorted p s) _ _ hmle (by simp)

theorem cut_valid : formulation.ValidCut Cut := by
  classical
  intro p v h s ⟨k0, hk0⟩
  set F : Finset (Fin p.nA) := univ.filter (fun a => p.tail a = s) with hF
  set T : Finset (Fin p.nA) := F.filter (fun a => v.y a = 1) with hT
  have hysum : ∑ a ∈ F, (v.y a : ℝ) = (T.card : ℝ) := by
    have : ∀ a, (v.y a : ℝ) = if v.y a = 1 then 1 else 0 := by
      intro a
      rcases h.hy_bin a with hj | hj <;> simp [hj]
    rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_boole, hT]
  have hlen : (originCaps p s).length = F.card := by
    have := congrArg Multiset.card (caps_mset p s)
    simpa using this
  -- the flow out of s covers the supply
  have hterm : ∀ k, (if p.O k = s then p.d k else 0) ≤ ∑ a ∈ F, v.x a k := by
    intro k
    have hfl := h.hflow s k
    have hin : 0 ≤ inflow p v s k :=
      Finset.sum_nonneg (fun a _ => h.hx_nn a k)
    have hout : outflow p v s k = ∑ a ∈ F, v.x a k := rfl
    by_cases hk : p.O k = s
    · have : supply p s k = p.d k := by simp [supply, hk]
      rw [if_pos hk]
      linarith
    · rw [if_neg hk, ← hout]
      exact Finset.sum_nonneg (fun a _ => h.hx_nn a k)
  have hsup : originSupply p s ≤ ∑ a ∈ F, ∑ k, v.x a k := by
    rw [Finset.sum_comm]
    unfold originSupply
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum (fun k _ => hterm k)
  have hcapT : ∑ a ∈ F, ∑ k, v.x a k ≤ ∑ a ∈ T, p.u a := by
    calc _ ≤ ∑ a ∈ F, p.u a * (v.y a : ℝ) := Finset.sum_le_sum (fun a _ => h.hcap a)
      _ = ∑ a ∈ T, p.u a := by
        rw [hT, Finset.sum_filter (s := F)]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rcases h.hy_bin a with hj | hj <;> simp [hj]
  have hbound := sum_le_caps p s T (fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2)
  have hpos : 0 < originSupply p s := by
    unfold originSupply
    refine Finset.sum_pos (fun k _ => p.hd_pos k) ⟨k0, by simp [hk0]⟩
  have hk1 : 1 ≤ T.card := by
    by_contra hc
    have : T = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [this] at hcapT
    simp at hcapT
    linarith
  have hkn : T.card ≤ (originCaps p s).length := by
    rw [hlen]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hex : ∃ n : ℕ, 1 ≤ n ∧ n ≤ (originCaps p s).length ∧
      originSupply p s ≤ ((originCaps p s).take n).sum :=
    ⟨T.card, hk1, hkn, by linarith⟩
  have hmin : originQ p s ≤ T.card := by
    unfold originQ
    rw [dif_pos hex]
    exact Nat.find_min' hex ⟨hk1, hkn, by linarith⟩
  rw [hysum]
  exact_mod_cast hmin

end EvoCut.Mcnd.CutProof
