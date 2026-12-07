/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_linotte_20261116_215959_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_linotte_20261116_215959_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut strengthens the MTZ formulation by combining triangle inequalities with arc connectivity constraints. The triangle inequalities ensure that no three cities form a subtour, while the arc connectivity prevents both directions of the same arc from being active simultaneously. Every feasible integer solution satisfies this cut because valid tours cannot contain subtours and must respect the d...
families:   subtour on 3 nodes; 2-cycle elimination; subtour on node sets
labels:     3-cycle (triangle) elimination; 2-cycle elimination on arc pairs; subtour elimination on small node sets; MTZ-based cycle exclusion; arc connectivity (x_ij + x_ji <= 1)
techniques: binary arc variables bounded in [0,1] so a sum exceeding the cap forces each term to equal 1; at most one incoming arc per node, so predecessors are unique; a set containing the depot and closed under predecessors is the whole node set; choose a node outside the set with maximal MTZ position and follow its outgoing arc to derive a contradiction; MTZ positions strictly increase along each used arc, so a cycle avoiding the depot is impossible; cycle through the depot contradicts cardinality: 2 or 3 nodes cannot cover all n nodes; case split on whether the smallest index node is the depot; violated triangle or 2-cycle forces all its arcs to 1, then omega/linear arithmetic closes the contradiction
summary:    The cut states that for any node triples i<j<k the arcs i->j, j->k, k->i cannot all be used, and that for pairs i<j the arcs i->j and j->i cannot both be used. The proof assumes violation, forces all arcs in the cycle to equal 1, and then either sums MTZ inequalities around the cycle to get a contradiction when the depot is not on it, or, when the depot is on it, shows via unique predecessors and a maximal-MTZ argument that the cycle's node set would be all nodes, contradicting that n exceeds its size.
lines:      126 (proof part 113)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_linotte_20261116_215959_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma uniq_pred {p : Params} {v : Vars p} (h : Feasible p v) {m m' t : Fin p.n}
  lemma closed_univ {p : Params} {v : Vars p} (h : Feasible p v) (S : Finset (Fin p.n))
  lemma dval (p : Params) : (depot p).val = 0 := rfl
  lemma two_cycle {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Triangle inequalities, arc connectivity and lifted arc constraints, for index triples and pairs i < j (< k). -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j k : Fin p.n, i < j → j < k → v.x i j + v.x j k + v.x k i ≤ 2) ∧
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1)

private lemma uniq_pred {p : Params} {v : Vars p} (h : Feasible p v) {m m' t : Fin p.n}
    (h1 : v.x m t = 1) (h2 : v.x m' t = 1) : m = m' := by
  by_contra hne
  have hs := h.hin t
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin p.n)), 0 ≤ v.x i t := by
    intro i _
    rcases h.hx_bin i t with h | h <;> omega
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {m, m'})
    (fun i _ _ => hnn i (Finset.mem_univ i))
  rw [Finset.sum_pair hne] at this
  omega

private lemma closed_univ {p : Params} {v : Vars p} (h : Feasible p v) (S : Finset (Fin p.n))
    (hd : depot p ∈ S) (hS : ∀ m t, v.x m t = 1 → t ∈ S → m ∈ S) : S = Finset.univ := by
  by_contra hne
  have hC : (Finset.univ \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    apply hne
    apply Finset.eq_univ_of_forall
    intro a
    by_contra ha
    have : a ∈ Finset.univ \ S := by simp [ha]
    rw [he] at this
    simp at this
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ v.u hC
  have hmS : m ∉ S := by simpa using hm
  have hs := h.hout m
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hs]; norm_num : ∑ j, v.x m j ≠ 0)
  have ht1 : v.x m t = 1 := by rcases h.hx_bin m t with h | h <;> omega
  have htS : t ∉ S := fun hts => hmS (hS m t ht1 hts)
  have hmd : m ≠ depot p := fun e => hmS (e ▸ hd)
  have htd : t ≠ depot p := fun e => htS (e ▸ hd)
  have htm : t ≠ m := by
    intro e; subst e; have := h.hx_self t; omega
  have h1 := h.hmtz m t hmd htd (Ne.symm htm)
  have h2 := hmax t (by simpa using htS)
  rw [ht1] at h1
  omega

private lemma dval (p : Params) : (depot p).val = 0 := rfl

private lemma two_cycle {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
    (hij : i < j) : v.x i j + v.x j i ≤ 1 := by
  have hn := p.hn
  by_contra hc
  have hnn : ∀ a b, 0 ≤ v.x a b := fun a b => by
    rcases h.hx_bin a b with h | h <;> omega
  have hle : ∀ a b, v.x a b ≤ 1 := fun a b => by
    rcases h.hx_bin a b with h | h <;> omega
  have a1 : v.x i j = 1 := by
    have := hnn i j; have := hle i j; have := hnn j i; have := hle j i; omega
  have a2 : v.x j i = 1 := by
    have := hnn i j; have := hle i j; have := hnn j i; have := hle j i; omega
  have hij' : i.val < j.val := hij
  have hjd : j ≠ depot p := fun e => by have := dval p; rw [← e] at this; omega
  by_cases hid : i = depot p
  · have := closed_univ h {i, j} (by simp [hid]) (by
      intro m t hmt ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl
      · right; exact uniq_pred h hmt a2
      · left; exact uniq_pred h hmt a1)
    have hc3 : ({i, j} : Finset (Fin p.n)).card ≤ 2 := Finset.card_le_two
    rw [this, Finset.card_univ, Fintype.card_fin] at hc3
    omega
  · have m1 := h.hmtz i j hid hjd (ne_of_lt hij)
    have m2 := h.hmtz j i hjd hid (ne_of_gt hij)
    rw [a1] at m1; rw [a2] at m2
    omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hn := p.hn
  have hnn : ∀ a b, 0 ≤ v.x a b := fun a b => by
    rcases h.hx_bin a b with h | h <;> omega
  have hle : ∀ a b, v.x a b ≤ 1 := fun a b => by
    rcases h.hx_bin a b with h | h <;> omega
  refine ⟨?_, fun i j hij => two_cycle h i j hij, fun i j hij => two_cycle h i j hij⟩
  intro i j k hij hjk
  by_contra hc
  have a1 : v.x i j = 1 := by
    have := hnn i j; have := hle i j; have := hnn j k; have := hle j k
    have := hnn k i; have := hle k i; omega
  have a2 : v.x j k = 1 := by
    have := hnn i j; have := hle i j; have := hnn j k; have := hle j k
    have := hnn k i; have := hle k i; omega
  have a3 : v.x k i = 1 := by
    have := hnn i j; have := hle i j; have := hnn j k; have := hle j k
    have := hnn k i; have := hle k i; omega
  have hij' : i.val < j.val := hij
  have hjk' : j.val < k.val := hjk
  have hjd : j ≠ depot p := fun e => by have := dval p; rw [← e] at this; omega
  have hkd : k ≠ depot p := fun e => by have := dval p; rw [← e] at this; omega
  by_cases hid : i = depot p
  · have := closed_univ h {i, j, k} (by simp [hid]) (by
      intro m t hmt ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl
      · right; right; exact uniq_pred h hmt a3
      · left; exact uniq_pred h hmt a1
      · right; left; exact uniq_pred h hmt a2)
    have hc3 : ({i, j, k} : Finset (Fin p.n)).card ≤ 3 := Finset.card_le_three
    rw [this, Finset.card_univ, Fintype.card_fin] at hc3
    omega
  · have m1 := h.hmtz i j hid hjd (ne_of_lt hij)
    have m2 := h.hmtz j k hjd hkd (ne_of_lt hjk)
    have m3 := h.hmtz k i hkd hid (ne_of_gt (lt_trans hij hjk))
    rw [a1] at m1; rw [a2] at m2; rw [a3] at m3
    omega

end EvoCut.Tsp.CutProof
