/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_bengali_20261116_215943_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_bengali_20261116_215943_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut combines the most effective elements of both parents by retaining the essential 2-cycle elimination constraints and implementing a robust hybrid neighborhood sizing strategy. It uses logarithmic scaling for close cities (like Parent 1) but with more controlled growth than Parent 2's approach, while maintaining the MTZ-based validity structure that strengthens the formulation. The cut bala...
families:   2-cycle elimination; subtour on 3 nodes
labels:     2-cycle elimination; triangle (3-cycle) elimination on ordered triples; subtour elimination for short cycles (size 2 and 3); MTZ-based cycle elimination with adaptive k-range
techniques: binary arc variables: violating a sum bound forces every arc in the cycle to equal 1; MTZ positions strictly increase along each arc between non-depot nodes, so a cycle avoiding the depot gives a contradiction by summing the inequalities; in-degree 1 at each node makes the predecessor unique (two arcs entering the same node coincide); a closed set containing the depot, closed under predecessors, with cardinality below n contradicts the existence of an unvisited node; pick the node of maximal MTZ position outside the closed set and follow its successor, giving a contradiction with MTZ; cycle through the depot is closed under predecessors, so the cycle node set {depot, j, k} is closed; nodes with index greater than the depot index are non-depot, so i<j<k gives j,k ≠ depot; the adaptive range extra(d) hypothesis on k is not needed: the triangle cut holds for all i<j<k
summary:    The cut forbids 2-cycles x[i,j]+x[j,i] ≤ 1 and directed triangles x[i,j]+x[j,k]+x[k,i] ≤ 2 for i<j<k within an adaptive range of k. The proof assumes the sum is violated so all arcs equal 1 by binarity; if the cycle avoids the depot, summing the MTZ inequalities around the cycle gives a contradiction, and if it contains the depot, the cycle's node set is closed under predecessors (by unique in-degree) with fewer than n nodes, contradicting the existence of a successor chain via a maximal-MTZ node outside the set.
lines:      142 (proof part 121)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_bengali_20261116_215943_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma in_unique {p : Params} {v : Vars p} (h : Feasible p v) {a c b : Fin p.n}
  lemma no_closed {p : Params} {v : Vars p} (h : Feasible p v) (A : Finset (Fin p.n))
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Number of extra cities `int(a * (1 + log(...)))` added to `j` in the Python loop, as a function of `dist = j - i`. -/
noncomputable def extra (d : ℕ) : ℕ :=
  if d ≤ 5 then ⌊(20 : ℝ) * (1 + Real.log ((d : ℝ) + 1))⌋₊
  else if d ≤ 15 then ⌊(15 : ℝ) * (1 + Real.log ((d : ℝ) - 4))⌋₊
  else if d ≤ 30 then ⌊(10 : ℝ) * (1 + Real.log ((d : ℝ) - 14))⌋₊
  else ⌊(5 : ℝ) * (1 + Real.log ((d : ℝ) - 29))⌋₊

/-- The cut: 2-cycle elimination for `i < j`, and the triangle constraints `x[i,j] + x[j,k] + x[k,i] ≤ 2` over the adaptive ranges of `k`. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ i j k : Fin p.n, i < j → j < k →
    k.val < j.val + extra (j.val - i.val) →
    v.x i j + v.x j k + v.x k i ≤ 2)

open EvoCut.Tsp in
private lemma in_unique {p : Params} {v : Vars p} (h : Feasible p v) {a c b : Fin p.n}
    (ha : v.x a b = 1) (hc : v.x c b = 1) : a = c := by
  by_contra hne
  have h1 := h.hin b
  have hsub : ({a, c} : Finset (Fin p.n)) ⊆ Finset.univ := Finset.subset_univ _
  have h2 : ∑ i ∈ ({a, c} : Finset (Fin p.n)), v.x i b ≤ ∑ i : Fin p.n, v.x i b := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro i _ _
    rcases h.hx_bin i b with h | h <;> omega
  rw [Finset.sum_pair hne] at h2
  omega

open EvoCut.Tsp in
private lemma no_closed {p : Params} {v : Vars p} (h : Feasible p v) (A : Finset (Fin p.n))
    (hd : depot p ∈ A) (hc : A.card < p.n)
    (hA : ∀ t ∈ A, ∀ s, v.x s t = 1 → s ∈ A) : False := by
  have hne : (Aᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    simp only [Fintype.card_fin]
    omega
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image Aᶜ v.u hne
  have hsA : s ∉ A := by simpa using hs
  have hsucc : ∃ t, v.x s t = 1 := by
    by_contra hno
    push_neg at hno
    have := h.hout s
    have h0 : ∑ j : Fin p.n, v.x s j = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rcases h.hx_bin s j with h' | h'
      · exact h'
      · exact absurd h' (hno j)
    omega
  obtain ⟨t, ht⟩ := hsucc
  have htA : t ∉ A := fun htA => hsA (hA t htA s ht)
  have hsd : s ≠ depot p := fun e => hsA (e ▸ hd)
  have htd : t ≠ depot p := fun e => htA (e ▸ hd)
  have hst : s ≠ t := by
    intro e
    have := h.hx_self s
    rw [e] at this ht
    omega
  have hm := h.hmtz s t hsd htd hst
  have hle := hmax t (by simpa using htA)
  rw [ht] at hm
  omega

open EvoCut.Tsp in
theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  change Feasible p v at h
  have hn := p.hn
  have hdep : ∀ i : Fin p.n, i < depot p → False := by
    intro i hi
    simp [depot, Fin.lt_def] at hi
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hjd : j ≠ depot p := by
      intro e
      exact hdep i (e ▸ hij)
    by_cases hid : i = depot p
    · by_contra hcon
      have b1 := h.hx_bin i j
      have b2 := h.hx_bin j i
      have e1 : v.x i j = 1 := by omega
      have e2 : v.x j i = 1 := by omega
      subst hid
      apply no_closed h {depot p, j} (by simp)
      · calc ({depot p, j} : Finset (Fin p.n)).card ≤ 2 := Finset.card_le_two
          _ < p.n := by omega
      · intro t ht s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with rfl | rfl
        · right; exact in_unique h hs e2
        · left; exact in_unique h hs e1
    · have m1 := h.hmtz i j hid hjd (ne_of_lt hij)
      have m2 := h.hmtz j i hjd hid (ne_of_gt hij)
      have b1 := h.hx_bin i j
      have b2 := h.hx_bin j i
      have hpn : (0:ℤ) < p.n := by exact_mod_cast (by omega : 0 < p.n)
      by_contra hcon
      have e1 : v.x i j = 1 := by omega
      have e2 : v.x j i = 1 := by omega
      rw [e1] at m1
      rw [e2] at m2
      omega
  · intro i j k hij hjk _
    have hjd : j ≠ depot p := by
      intro e
      exact hdep i (e ▸ hij)
    have hkd : k ≠ depot p := by
      intro e
      exact hdep j (e ▸ hjk)
    have b1 := h.hx_bin i j
    have b2 := h.hx_bin j k
    have b3 := h.hx_bin k i
    by_contra hcon
    have e1 : v.x i j = 1 := by omega
    have e2 : v.x j k = 1 := by omega
    have e3 : v.x k i = 1 := by omega
    by_cases hid : i = depot p
    · subst hid
      apply no_closed h {depot p, j, k} (by simp)
      · calc ({depot p, j, k} : Finset (Fin p.n)).card ≤ 3 := Finset.card_le_three
          _ < p.n := by omega
      · intro t ht s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with rfl | rfl | rfl
        · right; right; exact in_unique h hs e3
        · left; exact in_unique h hs e1
        · right; left; exact in_unique h hs e2
    · have m1 := h.hmtz i j hid hjd (ne_of_lt hij)
      have m2 := h.hmtz j k hjd hkd (ne_of_lt hjk)
      have m3 := h.hmtz k i hkd hid (ne_of_gt (lt_trans hij hjk))
      rw [e1] at m1
      rw [e2] at m2
      rw [e3] at m3
      omega

end EvoCut.Tsp.CutProof
