/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_linotte_20261111_014454_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_linotte_20261111_014454_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut combines the most effective elements from both parents by preserving the essential pairwise edge constraints that prevent 2-cycles (always valid), while intelligently merging their triangle inequality approaches. It maintains the depot-focused triangle inequalities from Parent 2 but enhances them with a more sophisticated selection criterion based on product divisibility patterns from Par...
families:   2-cycle elimination; subtour on 3 nodes; lifted MTZ
labels:     2-cycle elimination; depot triangle (3-cycle through depot) elimination; 3-cycle subtour elimination on non-depot node triples; MTZ-based subtour elimination
techniques: binary arc variables summing above 1 force both to equal 1; a tour enters each city exactly once (unique predecessor); a tour leaves each city exactly once; a node set closed under predecessors and containing the depot is all nodes (via max MTZ position outside the set); MTZ positions strictly increase along an arc between non-depot cities; a cyclic chain of arcs among non-depot cities gives a contradictory strict position increase; closed set of size 2 or 3 contradicts n being larger (cardinality bound); non-depot index is nonzero so it differs from the depot
summary:    The cut forbids 2-cycles between any pair of cities, 3-cycles through the depot for pairs with (i+j)%4=0, and 3-cycles among non-depot cities with product divisible by 6 and index sum below 2n, by bounding the sum of the arcs by 1 or 2. The proof assumes the arc sum is violated so the arcs are all 1; cycles avoiding the depot contradict strictly increasing MTZ positions, while cycles through the depot give a predecessor-closed set containing the depot that must be every node (by an MTZ maximality argument), contradicting its small cardinality.
lines:      148 (proof part 130)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_linotte_20261111_014454_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma nd {p : Params} (i : Fin p.n) (h : 1 ≤ i.val) : i ≠ depot p
  lemma all_mem {p : Params} {v : Vars p} (F : Feasible p v) (S : Finset (Fin p.n))
  lemma uniq_in {p : Params} {v : Vars p} (F : Feasible p v) (a m m' : Fin p.n)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The cut: pairwise 2-cycle constraints, depot triangles for (i+j)%4=0, and triangles with product divisible by 6 and i+j+k<2n (Lean index a = city a+1 minus 1). -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ i j : Fin p.n, 1 ≤ i.val → i < j →
    ((i.val + 1) + (j.val + 1)) % 4 = 0 →
    v.x (depot p) i + v.x i j + v.x j (depot p) ≤ 2) ∧
  (∀ i j k : Fin p.n, 1 ≤ i.val → i < j → j < k →
    ((i.val + 1) * (j.val + 1) * (k.val + 1)) % 6 = 0 →
    (i.val + 1) + (j.val + 1) + (k.val + 1) < 2 * p.n →
    v.x i j + v.x j k + v.x k i ≤ 2)

private lemma nd {p : Params} (i : Fin p.n) (h : 1 ≤ i.val) : i ≠ depot p := by
  intro e
  have := congrArg Fin.val e
  simp [depot] at this
  omega

private lemma all_mem {p : Params} {v : Vars p} (F : Feasible p v) (S : Finset (Fin p.n))
    (h0 : depot p ∈ S) (hS : ∀ a ∈ S, ∀ m, v.x m a = 1 → m ∈ S) : S = Finset.univ := by
  by_contra hne
  obtain ⟨k0, hk0⟩ : ∃ k, k ∉ S := by
    by_contra h
    push_neg at h
    exact hne (Finset.eq_univ_of_forall h)
  have hTne : (Finset.univ.filter (fun k => k ∉ S)).Nonempty := ⟨k0, by simp [hk0]⟩
  obtain ⟨k, hkT, hkmax⟩ := Finset.exists_max_image _ v.u hTne
  have hkS : k ∉ S := by simpa using hkT
  have hex : ∃ m, v.x k m = 1 := by
    by_contra h
    push_neg at h
    have h0' : ∑ j, v.x k j = 0 := Finset.sum_eq_zero (fun j _ => by
      rcases F.hx_bin k j with h0 | h1
      · exact h0
      · exact absurd h1 (h j))
    have := F.hout k
    omega
  obtain ⟨m, hm⟩ := hex
  have hmS : m ∉ S := fun h => hkS (hS m h k hm)
  have hmT : m ∈ Finset.univ.filter (fun k => k ∉ S) := by simp [hmS]
  have hkm : k ≠ m := by
    intro e
    subst e
    have := F.hx_self k
    omega
  have hkd : k ≠ depot p := fun e => hkS (by rw [e]; exact h0)
  have hmd : m ≠ depot p := fun e => hmS (by rw [e]; exact h0)
  have h1 := F.hmtz k m hkd hmd hkm
  have h2 := hkmax m hmT
  rw [hm] at h1
  linarith

private lemma uniq_in {p : Params} {v : Vars p} (F : Feasible p v) (a m m' : Fin p.n)
    (h : v.x m a = 1) (h' : v.x m' a = 1) : m = m' := by
  by_contra hne
  have hle : ∑ i ∈ ({m, m'} : Finset (Fin p.n)), v.x i a ≤ ∑ i, v.x i a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => by rcases F.hx_bin i a with h | h <;> omega)
  rw [Finset.sum_pair hne] at hle
  have := F.hin a
  omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v F
  have hn := p.hn
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    by_contra hcon
    have bi := F.hx_bin i j
    have bj := F.hx_bin j i
    have e1 : v.x i j = 1 := by omega
    have e2 : v.x j i = 1 := by omega
    have hjv : 1 ≤ j.val := by
      have := Fin.lt_def.mp hij
      omega
    have hjd := nd j hjv
    by_cases hi : 1 ≤ i.val
    · have hid := nd i hi
      have hne : i ≠ j := ne_of_lt hij
      have a1 := F.hmtz i j hid hjd hne
      have a2 := F.hmtz j i hjd hid hne.symm
      rw [e1] at a1
      rw [e2] at a2
      linarith
    · have hi0 : i = depot p := by
        apply Fin.ext
        simp [depot]
        omega
      subst hi0
      have hS := all_mem F {depot p, j} (by simp) (by
        intro a ha m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with rfl | rfl
        · exact Or.inr (uniq_in F _ _ _ hm e2)
        · exact Or.inl (uniq_in F _ _ _ hm e1))
      have hc := Finset.card_le_two (a := depot p) (b := j)
      rw [hS] at hc
      simp at hc
      omega
  · intro i j hi hij hmod
    by_contra hcon
    have hjv : 1 ≤ j.val := by
      have := Fin.lt_def.mp hij
      omega
    have b1 := F.hx_bin (depot p) i
    have b2 := F.hx_bin i j
    have b3 := F.hx_bin j (depot p)
    have e1 : v.x (depot p) i = 1 := by omega
    have e2 : v.x i j = 1 := by omega
    have e3 : v.x j (depot p) = 1 := by omega
    have hS := all_mem F {depot p, i, j} (by simp) (by
      intro a ha m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl
      · exact Or.inr (Or.inr (uniq_in F _ _ _ hm e3))
      · exact Or.inl (uniq_in F _ _ _ hm e1)
      · exact Or.inr (Or.inl (uniq_in F _ _ _ hm e2)))
    have hc := Finset.card_le_three (a := depot p) (b := i) (c := j)
    rw [hS] at hc
    simp at hc
    omega
  · intro i j k hi hij hjk _ _
    by_contra hcon
    have hjv : 1 ≤ j.val := by
      have := Fin.lt_def.mp hij
      omega
    have hkv : 1 ≤ k.val := by
      have := Fin.lt_def.mp hjk
      omega
    have b1 := F.hx_bin i j
    have b2 := F.hx_bin j k
    have b3 := F.hx_bin k i
    have e1 : v.x i j = 1 := by omega
    have e2 : v.x j k = 1 := by omega
    have e3 : v.x k i = 1 := by omega
    have a1 := F.hmtz i j (nd i hi) (nd j hjv) (ne_of_lt hij)
    have a2 := F.hmtz j k (nd j hjv) (nd k hkv) (ne_of_lt hjk)
    have a3 := F.hmtz k i (nd k hkv) (nd i hi) (ne_of_lt (hij.trans hjk)).symm
    rw [e1] at a1
    rw [e2] at a2
    rw [e3] at a3
    linarith
