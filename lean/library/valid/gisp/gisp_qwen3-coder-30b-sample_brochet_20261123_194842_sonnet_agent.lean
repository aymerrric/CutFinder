/- LIBRARY LABELS
name:       gisp_qwen3-coder-30b-sample_brochet_20261123_194842_sonnet_agent
claim:      valid
problem:    gisp
python:     gisp_qwen3-coder-30b-sample_brochet_20261123_194842_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The proposed cut is a clique inequality derived from the structure of removable edges. In GISP, nodes chosen together cannot share a permanent edge, and if they share a removable edge, that edge must be removed. A key observation is that if we have a set of nodes where every pair is connected by a removable edge (a clique in the removable graph), then at most one node from this clique can be selec...
families:   clique with removable edges
labels:     clique inequality on removable-edge conflict graph; greedy maximal clique cut sum x - sum y <= 1; edge-node clique cover (GISP clique cuts)
techniques: greedy clique construction yields pairwise adjacent nodes (fold invariant by induction); list fold over visited nodes preserves clique property; binary x: sum over clique equals cardinality of selected subset T; edge constraint x_u + x_v - y_e <= 1 forces y_e = 1 when both endpoints selected; sum of y over clique edges bounded below by number of edges inside T (nonnegative subset sum); double counting: ordered pairs in T.offDiag are covered by edges with two orientations, so t(t-1) <= 2|ET|; surjection from edges times orientation onto offDiag gives cardinality bound; quadratic inequality (t-1)(t-2) >= 0 gives t - t(t-1)/2 <= 1
summary:    The cut says that for each greedily built clique of removable-edge-adjacent nodes, the number of selected nodes minus the number of removed edges inside the clique is at most 1. The proof shows greedy cliques are pairwise adjacent, then with t selected nodes in the clique, all t(t-1)/2 edges among them must be removed (y=1), so the sum is at most t - t(t-1)/2 <= 1 by (t-1)(t-2) >= 0.
lines:      155 (proof part 123)
prover:     sonnet agent   source: gisp_qwen3-coder-30b-sample_brochet_20261123_194842_sonnet_agent   added: 2026-12-02
lemmas:
  def adjR (p : Params) (i j : Fin p.n) : Prop
  def IsCl (p : Params) (C : Finset (Fin p.n)) : Prop
  lemma adjR_symm' (p : Params) {i j : Fin p.n} (h : adjR p i j) : adjR p j i
  lemma fold_cl (p : Params) (L : List (Fin p.n))
  lemma greedyClique_cl (p : Params) (node : Fin p.n) : IsCl p (greedyClique p node)
  lemma greedyCliques_cl (p : Params) : ∀ C ∈ greedyCliques p, IsCl p C
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Gisp

open BigOperators Finset

namespace EvoCut.Gisp.CutProof

open Classical

/-- Two nodes are joined by a removable edge (the `adj` sets in the Python code). -/
def adjR (p : Params) (i j : Fin p.n) : Prop :=
  ∃ e : Fin p.nR, (p.ru e = i ∧ p.rv e = j) ∨ (p.ru e = j ∧ p.rv e = i)

/-- Greedy clique from `node`: neighbours scanned in increasing order, added if adjacent to all current members. -/
noncomputable def greedyClique (p : Params) (node : Fin p.n) : Finset (Fin p.n) :=
  ((List.finRange p.n).filter (fun nb => decide (adjR p node nb))).foldl
    (fun C nb => if ∀ v ∈ C, adjR p v nb then insert nb C else C) {node}

/-- The list `max_cliques` built by the Python loop over nodes (skipping visited ones). -/
noncomputable def greedyCliques (p : Params) : List (Finset (Fin p.n)) :=
  ((List.finRange p.n).foldl
    (fun (s : Finset (Fin p.n) × List (Finset (Fin p.n))) node =>
      if node ∈ s.1 then s
      else (s.1 ∪ greedyClique p node, s.2 ++ [greedyClique p node]))
    (∅, [])).2

/-- The clique cuts: for each greedy clique with more than one node and at least one removable edge inside, sum x - sum y ≤ 1. -/
noncomputable def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ C ∈ greedyCliques p, 1 < C.card →
    (∃ e : Fin p.nR, p.ru e ∈ C ∧ p.rv e ∈ C) →
      (∑ i ∈ C, v.x i) - (∑ e ∈ (Finset.univ.filter (fun e : Fin p.nR => p.ru e ∈ C ∧ p.rv e ∈ C)), v.y e) ≤ 1

private def IsCl (p : Params) (C : Finset (Fin p.n)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b → adjR p a b

private lemma adjR_symm' (p : Params) {i j : Fin p.n} (h : adjR p i j) : adjR p j i := by
  obtain ⟨e, he | he⟩ := h
  · exact ⟨e, Or.inr he⟩
  · exact ⟨e, Or.inl he⟩

private lemma fold_cl (p : Params) (L : List (Fin p.n)) :
    ∀ C : Finset (Fin p.n), IsCl p C →
      IsCl p (L.foldl (fun C nb => if ∀ v ∈ C, adjR p v nb then insert nb C else C) C) := by
  induction L with
  | nil => intro C h; simpa using h
  | cons nb L ih =>
    intro C hC
    simp only [List.foldl_cons]
    apply ih
    split_ifs with hall
    · intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact adjR_symm' p (hall b hb)
      · exact hall a ha
      · exact hC a ha b hb hab
    · exact hC

private lemma greedyClique_cl (p : Params) (node : Fin p.n) : IsCl p (greedyClique p node) := by
  unfold greedyClique
  apply fold_cl p
  intro a ha b hb hab
  rw [Finset.mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hab

private lemma greedyCliques_cl (p : Params) : ∀ C ∈ greedyCliques p, IsCl p C := by
  unfold greedyCliques
  have key : ∀ (L : List (Fin p.n)) (s : Finset (Fin p.n) × List (Finset (Fin p.n))),
      (∀ C ∈ s.2, IsCl p C) →
      ∀ C ∈ (L.foldl
        (fun (s : Finset (Fin p.n) × List (Finset (Fin p.n))) node =>
          if node ∈ s.1 then s
          else (s.1 ∪ greedyClique p node, s.2 ++ [greedyClique p node])) s).2, IsCl p C := by
    intro L
    induction L with
    | nil => intro s hs; simpa using hs
    | cons node L ih =>
      intro s hs
      simp only [List.foldl_cons]
      apply ih
      split_ifs with h
      · exact hs
      · intro C hC
        simp only [List.mem_append, List.mem_singleton] at hC
        rcases hC with hC | rfl
        · exact hs C hC
        · exact greedyClique_cl p node
  exact key _ _ (by intro C hC; simp at hC)

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf C hC hcard hex
  have hcl := greedyCliques_cl p C hC
  have hf' : Feasible p v := hf
  set T : Finset (Fin p.n) := C.filter (fun i => v.x i = 1) with hT
  set ET : Finset (Fin p.nR) := Finset.univ.filter (fun e : Fin p.nR => p.ru e ∈ T ∧ p.rv e ∈ T) with hET
  have hsx : (∑ i ∈ C, v.x i) = (T.card : ℤ) := by
    rw [hT, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rcases hf'.hx_bin i with h | h <;> simp [h]
  have hsub : ET ⊆ Finset.univ.filter (fun e : Fin p.nR => p.ru e ∈ C ∧ p.rv e ∈ C) := by
    intro e he
    simp only [hET, Finset.mem_filter, Finset.mem_univ, true_and, hT] at he ⊢
    exact ⟨he.1.1, he.2.1⟩
  have hy1 : ∀ e ∈ ET, v.y e = 1 := by
    intro e he
    simp only [hET, Finset.mem_filter, Finset.mem_univ, true_and, hT] at he
    have h1 := hf'.hrem e
    have h2 := he.1.2
    have h3 := he.2.2
    rcases hf'.hy_bin e with h | h
    · rw [h2, h3, h] at h1; omega
    · exact h
  have hsy : (ET.card : ℤ) ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin p.nR => p.ru e ∈ C ∧ p.rv e ∈ C), v.y e := by
    calc (ET.card : ℤ) = ∑ e ∈ ET, v.y e := by
          rw [Finset.sum_congr rfl hy1]; simp
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro e _ _
          rcases hf'.hy_bin e with h | h <;> omega
  have hoff : T.offDiag.card ≤ (ET ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_surjOn (fun q : Fin p.nR × Bool => if q.2 then (p.ru q.1, p.rv q.1) else (p.rv q.1, p.ru q.1))
    intro ij hij
    rw [Finset.mem_coe, Finset.mem_offDiag] at hij
    obtain ⟨hi, hj, hne⟩ := hij
    have hiC : ij.1 ∈ C := (Finset.mem_filter.mp hi).1
    have hjC : ij.2 ∈ C := (Finset.mem_filter.mp hj).1
    obtain ⟨e, he | he⟩ := hcl _ hiC _ hjC hne
    · refine ⟨(e, true), ?_, ?_⟩
      · simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, hET, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        rw [he.1, he.2]; exact ⟨hi, hj⟩
      · simp [he.1, he.2]
    · refine ⟨(e, false), ?_, ?_⟩
      · simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, hET, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        rw [he.1, he.2]; exact ⟨hj, hi⟩
      · simp [he.1, he.2]
  rw [Finset.card_product, Finset.offDiag_card] at hoff
  simp only [Finset.card_univ, Fintype.card_bool] at hoff
  have hle : T.card ≤ T.card * T.card := Nat.le_mul_self _
  have hz : ((T.card * T.card - T.card : ℕ) : ℤ) = (T.card : ℤ) * T.card - T.card := by
    rw [Nat.cast_sub hle]; push_cast; ring
  have hoff' : (T.card : ℤ) * T.card - T.card ≤ 2 * ET.card := by
    have := (Nat.cast_le (α := ℤ)).mpr hoff
    rw [hz] at this; push_cast at this; linarith
  rw [hsx]
  have h12 : ((T.card : ℤ) - 1) * ((T.card : ℤ) - 2) ≥ 0 := by
    rcases Nat.lt_or_ge T.card 2 with h | h
    · interval_cases T.card <;> simp
    · have : (2 : ℤ) ≤ T.card := by exact_mod_cast h
      nlinarith
  nlinarith

end EvoCut.Gisp.CutProof
