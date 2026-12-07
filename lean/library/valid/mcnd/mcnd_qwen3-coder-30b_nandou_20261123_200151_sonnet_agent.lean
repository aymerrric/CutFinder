/- LIBRARY LABELS
name:       mcnd_qwen3-coder-30b_nandou_20261123_200151_sonnet_agent
claim:      valid
problem:    mcnd
python:     mcnd_qwen3-coder-30b_nandou_20261123_200151_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut uses a valid lifting approach that ensures if any commodity is routed through an origin node, the total capacity of open arcs from that node must be sufficient to carry the full demand. The constraint prevents partial utilization by requiring that when arcs are opened for routing, they collectively provide at least the demand amount, but it's formulated in a way that maintains feasibility...
families:   minimum number of open arcs; cut-set capacity cover
labels:     minimum number of open arcs out of origin (cardinality cover by sorted capacities); aggregate outgoing capacity cover of origin supply; single-commodity demand bound on outgoing capacity; average-capacity bound on outgoing arcs (supply times open fraction); origin cut-set inequalities on arcs leaving a node
techniques: binary arc variables: sum of y over outgoing arcs equals the cardinality of the set of open arcs; flow conservation at the origin gives outgoing flow of commodity k at least d_k, and at least 0 for other commodities; summing over commodities and swapping sums gives total outgoing flow at least origin supply; arc capacity linking x <= u*y bounds outgoing flow by sum of u over open arcs; sum of any n capacities is at most the sum of the n largest (multiset/induction exchange lemma on a sorted list); insertion-sorted capacity list is a permutation of the outgoing capacities and is pairwise decreasing; Nat.find minimality: the smallest n whose top-n capacities cover supply is at most the number of open arcs; positive demands imply open arcs exist, so supply is at most the outgoing capacity and each demand d_k is at most that capacity
summary:    For each origin node s with outgoing arcs, the cut requires at least q open outgoing arcs (q is the fewest top capacities covering the origin supply), outgoing capacity at least the supply and at least each origin demand, and an average-capacity bound supply*sum(y)/|arcs| <= sum(u*y). The proof derives outgoing flow at least supply from flow conservation, bounds it by the capacity of the open arcs, compares the open-arc capacities with the sorted top-n sum via a multiset induction lemma to get q <= #open, and gets the average bound by nlinarith from #open <= |arcs| and supply <= capacity.
lines:      183 (proof part 144)
prover:     sonnet agent   source: mcnd_qwen3-coder-30b_nandou_20261123_200151_sonnet_agent   added: 2026-12-05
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
/-- Arcs leaving node `s` (Python `arcs_from_s`). -/
noncomputable def originArcs (p : Params) (s : Fin p.nN) : Finset (Fin p.nA) :=
  univ.filter (fun a => p.tail a = s)

/-- Total demand of the commodities whose origin is `s` (Python `supply`). -/
noncomputable def originSupply (p : Params) (s : Fin p.nN) : ℝ :=
  ∑ k ∈ univ.filter (fun k => p.O k = s), p.d k

open Classical in
/-- Capacities of the arcs leaving `s`, sorted in decreasing order (Python `caps`). -/
noncomputable def originCaps (p : Params) (s : Fin p.nN) : List ℝ :=
  ((originArcs p s).toList.map p.u).insertionSort (fun a b => b ≤ a)

open Classical in
/-- Smallest `n` in `1..len` whose `n` largest capacities sum to at least the supply, else `len` (Python `q`). -/
noncomputable def originQ (p : Params) (s : Fin p.nN) : ℕ :=
  if h : ∃ n : ℕ, 1 ≤ n ∧ n ≤ (originCaps p s).length ∧
      originSupply p s ≤ ((originCaps p s).take n).sum
  then Nat.find h else (originCaps p s).length

/-- The cut: for every origin node `s` with outgoing arcs, the constraints added by the Python code. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ s : Fin p.nN, (∃ k, p.O k = s) → (originArcs p s).Nonempty →
    ((originQ p s : ℝ) ≤ ∑ a ∈ originArcs p s, (v.y a : ℝ)) ∧
    (originSupply p s ≤ ∑ a ∈ originArcs p s, p.u a * (v.y a : ℝ)) ∧
    (∀ k, p.O k = s → p.d k ≤ ∑ a ∈ originArcs p s, p.u a * (v.y a : ℝ)) ∧
    (originQ p s < (originArcs p s).card →
      originSupply p s * (∑ a ∈ originArcs p s, (v.y a : ℝ)) / ((originArcs p s).card : ℝ)
        ≤ ∑ a ∈ originArcs p s, p.u a * (v.y a : ℝ)) ∧
    (∀ k, p.O k = s → p.d k ≤ ∑ a ∈ originArcs p s, p.u a * (v.y a : ℝ))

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
  exact List.pairwise_insertionSort _ _

private lemma caps_mset (p : Params) (s : Fin p.nN) :
    ((originCaps p s : List ℝ) : Multiset ℝ) =
      ((originArcs p s).val.map p.u) := by
  classical
  unfold originCaps
  rw [Multiset.coe_eq_coe.mpr (List.perm_insertionSort _ _), ← Multiset.map_coe,
    Finset.coe_toList]

private lemma sum_le_caps (p : Params) (s : Fin p.nN) (T : Finset (Fin p.nA))
    (hT : ∀ a ∈ T, a ∈ originArcs p s) :
    ∑ a ∈ T, p.u a ≤ ((originCaps p s).take T.card).sum := by
  classical
  have hmle : T.val.map p.u ≤ ((originCaps p s : List ℝ) : Multiset ℝ) := by
    rw [caps_mset]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr (fun a ha => hT a ha))
  exact key_take _ (caps_sorted p s) _ _ hmle (by simp)

theorem cut_valid : formulation.ValidCut Cut := by
  classical
  intro p v h s ⟨k0, hk0⟩ hne
  set F : Finset (Fin p.nA) := originArcs p s with hF
  set T : Finset (Fin p.nA) := F.filter (fun a => v.y a = 1) with hT
  have hysum : ∑ a ∈ F, (v.y a : ℝ) = (T.card : ℝ) := by
    have : ∀ a, (v.y a : ℝ) = if v.y a = 1 then 1 else 0 := by
      intro a
      rcases h.hy_bin a with hj | hj <;> simp [hj]
    rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_boole, hT]
  have hlen : (originCaps p s).length = F.card := by
    have := congrArg Multiset.card (caps_mset p s)
    simpa using this
  have hterm : ∀ k, (if p.O k = s then p.d k else 0) ≤ ∑ a ∈ F, v.x a k := by
    intro k
    have hfl := h.hflow s k
    have hin : 0 ≤ inflow p v s k :=
      Finset.sum_nonneg (fun a _ => h.hx_nn a k)
    have hout : outflow p v s k = ∑ a ∈ F, v.x a k := by
      unfold outflow
      refine Finset.sum_congr (by ext a; simp [hF, originArcs]) (fun _ _ => rfl)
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
  have hcapF : ∑ a ∈ F, ∑ k, v.x a k ≤ ∑ a ∈ F, p.u a * (v.y a : ℝ) :=
    Finset.sum_le_sum (fun a _ => h.hcap a)
  have hcapT : ∑ a ∈ F, p.u a * (v.y a : ℝ) = ∑ a ∈ T, p.u a := by
    rw [hT, Finset.sum_filter (s := F)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rcases h.hy_bin a with hj | hj <;> simp [hj]
  have hbound := sum_le_caps p s T (fun a ha => (Finset.mem_filter.mp ha).1)
  have hpos : 0 < originSupply p s := by
    unfold originSupply
    refine Finset.sum_pos (fun k _ => p.hd_pos k) ⟨k0, by simp [hk0]⟩
  have hU : originSupply p s ≤ ∑ a ∈ F, p.u a * (v.y a : ℝ) := by linarith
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
  have hdk : ∀ k, p.O k = s → p.d k ≤ ∑ a ∈ F, p.u a * (v.y a : ℝ) := by
    intro k hk
    refine le_trans ?_ hU
    unfold originSupply
    exact Finset.single_le_sum (f := p.d) (fun k _ => (p.hd_pos k).le) (by simp [hk])
  have hcardpos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hne.card_pos
  have hTle : (T.card : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  refine ⟨?_, hU, hdk, ?_, hdk⟩
  · rw [hysum]; exact_mod_cast hmin
  · intro _
    rw [hysum, div_le_iff₀ hcardpos]
    nlinarith [hU, hpos, hTle]

end EvoCut.Mcnd.CutProof
