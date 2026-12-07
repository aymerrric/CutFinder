/- LIBRARY LABELS
name:       gisp_qwen3-coder-30b_requin_20261113_224049_sonnet_agent
claim:      valid
problem:    gisp
python:     gisp_qwen3-coder-30b_requin_20261113_224049_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The cut is based on clique inequalities from the removable edge graph, which is a valid approach for strengthening the formulation. However, this implementation has issues with clique detection and constraint formulation that can lead to weak cuts or even invalid constraints. A better approach would be to use a more robust clique detection method (like finding maximal cliques using a known algorit...
families:   clique with removable edges
labels:     clique inequality on removable-edge graph; node-edge packing clique cut x(S) <= 1 + y(E(S)); removable-edge clique cover of node selections
techniques: binary x makes sum over S equal the count of nodes with x = 1; if at most one selected node in S the bound follows from nonnegativity of y; fix one selected node a and pair it with every other selected node in the clique; clique property supplies a removable edge between each pair of selected nodes, handling both orientations i<j; removable edge with both endpoints selected forces y = 1 by the removal-linking constraint; choose an edge per node gives an injective map from selected nodes minus a into edges; sum of nonnegative y over the image subset is at most the sum over all edges inside S; counting: |T| - 1 edges with y = 1 gives x(S) <= 1 + y(E(S))
summary:    The cut says that for any clique S of at least 2 nodes in the removable-edge graph, the number of selected nodes in S exceeds 1 by at most the total y over removable edges inside S. The proof splits on whether at most one node of S is selected (trivial by y >= 0), otherwise fixes a selected node a, picks an injective family of removable edges from a to the other selected nodes, shows each has y = 1 by the linking constraint, and bounds the edge sum below by |T| - 1 using nonnegativity of the remaining y terms.
lines:      91 (proof part 75)
prover:     sonnet agent   source: gisp_qwen3-coder-30b_requin_20261113_224049_sonnet_agent   added: 2026-12-02
lemmas:
  def IsRemCliqueSet (p : Params) (S : Finset (Fin p.n)) : Prop
  def Cut (p : Params) (v : Vars p) : Prop
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Gisp

open BigOperators Finset

namespace EvoCut.Gisp.CutProof

/-- The cliques of the removable-edge graph with at least 2 nodes: every pair of distinct nodes in `S` is joined by a removable edge. -/
def IsRemCliqueSet (p : Params) (S : Finset (Fin p.n)) : Prop :=
  2 ≤ S.card ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → ∃ e : Fin p.nR, p.ru e = i ∧ p.rv e = j

/-- For every such clique `S`, the sum of `x` over `S` is at most 1 plus the sum of `y` over the removable edges inside `S`. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ S : Finset (Fin p.n), IsRemCliqueSet p S →
    (∑ i ∈ S, v.x i) ≤ 1 + ∑ e : Fin p.nR, (if p.ru e ∈ S ∧ p.rv e ∈ S then v.y e else 0)

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf S hS
  obtain ⟨hcard, hcl⟩ := hS
  classical
  have hy0 : ∀ e, 0 ≤ v.y e := fun e => by rcases hf.hy_bin e with h | h <;> omega
  have hsum : (∑ i ∈ S, v.x i) = ((S.filter (fun i => v.x i = 1)).card : ℤ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hf.hx_bin i with h | h <;> simp [h]
  have hR0 : 0 ≤ ∑ e : Fin p.nR, (if p.ru e ∈ S ∧ p.rv e ∈ S then v.y e else 0) :=
    Finset.sum_nonneg fun e _ => by split_ifs <;> simp [hy0 e]
  rw [hsum]
  set T := S.filter (fun i => v.x i = 1) with hT
  by_cases ht : T.card ≤ 1
  · have : (T.card : ℤ) ≤ 1 := by exact_mod_cast ht
    omega
  · push_neg at ht
    obtain ⟨a, ha⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
    have haT := Finset.mem_filter.mp ha
    have hex : ∀ b ∈ T.erase a, ∃ e : Fin p.nR,
        (p.ru e = a ∧ p.rv e = b) ∨ (p.ru e = b ∧ p.rv e = a) := by
      intro b hb
      have hbT := Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)
      have hne : b ≠ a := Finset.ne_of_mem_erase hb
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨e, h1, h2⟩ := hcl b hbT.1 a haT.1 h
        exact ⟨e, Or.inr ⟨h1, h2⟩⟩
      · obtain ⟨e, h1, h2⟩ := hcl a haT.1 b hbT.1 h
        exact ⟨e, Or.inl ⟨h1, h2⟩⟩
    have hne' : (T.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
    obtain ⟨b0, hb0⟩ := hne'
    haveI : Nonempty (Fin p.nR) := ⟨(hex b0 hb0).choose⟩
    choose! f hf' using hex
    have hinj : Set.InjOn f (T.erase a : Set (Fin p.n)) := by
      intro b hb b' hb' hbb
      have hb1 := Finset.ne_of_mem_erase hb
      have hb2 := Finset.ne_of_mem_erase hb'
      have h1 := hf' b hb
      have h2 := hf' b' hb'
      rw [hbb] at h1
      rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
      · exact h1'.symm.trans h2'
      · exact absurd (h1.symm.trans h2) (Ne.symm hb2)
      · exact absurd (h1.symm.trans h2) hb1
      · exact h1.symm.trans h2
    have hyf : ∀ b ∈ T.erase a, v.y (f b) = 1 := by
      intro b hb
      have hbT := Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)
      have := hf.hrem (f b)
      have hb' := hf.hy_bin (f b)
      rcases hf' b hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at this <;>
        omega
    have hmem : ∀ b ∈ T.erase a, p.ru (f b) ∈ S ∧ p.rv (f b) ∈ S := by
      intro b hb
      have hbT := Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)
      rcases hf' b hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact ⟨haT.1, hbT.1⟩
      · exact ⟨hbT.1, haT.1⟩
    have hle : ∑ e ∈ (T.erase a).image f, (if p.ru e ∈ S ∧ p.rv e ∈ S then v.y e else 0)
        ≤ ∑ e : Fin p.nR, (if p.ru e ∈ S ∧ p.rv e ∈ S then v.y e else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun e _ _ => by split_ifs <;> simp [hy0 e]
    rw [Finset.sum_image hinj] at hle
    have heq : ∑ b ∈ T.erase a, (if p.ru (f b) ∈ S ∧ p.rv (f b) ∈ S then v.y (f b) else 0)
        = ((T.erase a).card : ℤ) := by
      rw [Finset.card_eq_sum_ones]
      push_cast
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [if_pos (hmem b hb), hyf b hb]
    have hc : ((T.erase a).card : ℤ) = T.card - 1 := by
      rw [Finset.card_erase_of_mem ha]
      have : 1 ≤ T.card := by omega
      push_cast [this]; ring
    omega
