/- LIBRARY LABELS
name:       gisp_qwen3-coder-30b-recall_barbue_20261123_200455_sonnet_agent
claim:      valid
problem:    gisp
python:     gisp_qwen3-coder-30b-recall_barbue_20261123_200455_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The most effective known cut for this problem is the clique inequality, which is a generalization of the independent set constraint. For any subset of nodes that forms a clique in the conflict graph (where edges represent conflicts), we cannot select more than one node from this clique. This cut is particularly powerful because it directly addresses the core structure of the problem where permanen...
families:   clique of permanent edges; edge conflict
labels:     clique inequalities on the conflict graph; greedy maximal clique cuts; edge (pairwise conflict) packing constraints x_a + x_b <= 1
techniques: a permanent conflict edge gives x_a + x_b <= 1 in either direction; conflict adjacency is symmetric; the greedy scan keeps the set pairwise adjacent (fold induction); the singleton start set is trivially a clique; in a clique with binary x, if one node has x = 1 all others are 0 (pairwise edge constraints); sum over a set with a single possible nonzero term equals that term; if no node in the clique has x = 1 then all binaries are 0 and the sum is 0; the restriction to the first 5 nodes with nontrivial cliques is dropped since the inequality holds for every clique
summary:    The cut states that for each node whose greedy conflict-graph clique has more than one node (limited to the first five such nodes), the sum of x over that clique is at most 1. The proof shows the greedy construction always yields a pairwise-adjacent set by fold induction, then uses the edge constraints and binarity of x to show that at most one node in such a clique can equal 1.
lines:      94 (proof part 65)
prover:     sonnet agent   source: gisp_qwen3-coder-30b-recall_barbue_20261123_200455_sonnet_agent   added: 2026-12-01
lemmas:
  def conflictAdj (p : Params) (a b : Fin p.n) : Prop
  lemma adj_symm (p : Params) {a b : Fin p.n} (h : conflictAdj p a b) : conflictAdj p b a
  lemma adj_le (p : Params) (v : Vars p) (hf : Feasible p v) {a b : Fin p.n}
  def IsCl (p : Params) (S : Finset (Fin p.n)) : Prop
  lemma fold_cl (p : Params) (start : Fin p.n) (l : List (Fin p.n))
  lemma greedy_cl (p : Params) (i : Fin p.n) : IsCl p (greedyClique p i)
  lemma clique_sum (p : Params) (v : Vars p) (hf : Feasible p v) (S : Finset (Fin p.n))
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Gisp

open BigOperators Finset

namespace EvoCut.Gisp.CutProof

open Classical in
/-- Conflict-graph adjacency: `a` and `b` are joined by a permanent edge (either direction). -/
def conflictAdj (p : Params) (a b : Fin p.n) : Prop :=
  ∃ e : Fin p.nP, (p.pu e = a ∧ p.pv e = b) ∨ (p.pu e = b ∧ p.pv e = a)

open Classical in
/-- One step of the greedy clique growth: add `node` if it differs from `start` and is adjacent to every member. -/
noncomputable def cliqueStep (p : Params) (start : Fin p.n) (S : Finset (Fin p.n)) (node : Fin p.n) :
    Finset (Fin p.n) :=
  if node ≠ start ∧ ∀ c ∈ S, conflictAdj p c node then insert node S else S

/-- The greedy clique `find_maximal_clique(start)`: scan nodes in order starting from `{start}`. -/
noncomputable def greedyClique (p : Params) (start : Fin p.n) : Finset (Fin p.n) :=
  (List.finRange p.n).foldl (cliqueStep p start) {start}

open Classical in
/-- The clique inequalities for the first 5 nodes `i` (in order) whose greedy clique has size > 1. -/
noncomputable def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ i : Fin p.n, 1 < (greedyClique p i).card →
    (Finset.univ.filter (fun j : Fin p.n => j < i ∧ 1 < (greedyClique p j).card)).card < 5 →
    ∑ node ∈ greedyClique p i, v.x node ≤ 1

private lemma adj_symm (p : Params) {a b : Fin p.n} (h : conflictAdj p a b) : conflictAdj p b a := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.symm⟩

private lemma adj_le (p : Params) (v : Vars p) (hf : Feasible p v) {a b : Fin p.n}
    (h : conflictAdj p a b) : v.x a + v.x b ≤ 1 := by
  obtain ⟨e, he | he⟩ := h
  · have := hf.hperm e
    rw [he.1, he.2] at this
    exact this
  · have := hf.hperm e
    rw [he.1, he.2] at this
    linarith

private def IsCl (p : Params) (S : Finset (Fin p.n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → conflictAdj p a b

private lemma fold_cl (p : Params) (start : Fin p.n) (l : List (Fin p.n)) :
    ∀ S : Finset (Fin p.n), IsCl p S → IsCl p (l.foldl (cliqueStep p start) S) := by
  induction l with
  | nil => intro S h; exact h
  | cons a l ih =>
    intro S hS
    apply ih
    unfold cliqueStep
    split_ifs with hc
    · intro u hu w hw huw
      rw [Finset.mem_insert] at hu hw
      rcases hu with rfl | hu <;> rcases hw with rfl | hw
      · exact absurd rfl huw
      · exact adj_symm p (hc.2 w hw)
      · exact hc.2 u hu
      · exact hS u hu w hw huw
    · exact hS

private lemma greedy_cl (p : Params) (i : Fin p.n) : IsCl p (greedyClique p i) := by
  unfold greedyClique
  apply fold_cl
  intro a ha b hb hab
  simp at ha hb
  exact absurd (ha.trans hb.symm) hab

private lemma clique_sum (p : Params) (v : Vars p) (hf : Feasible p v) (S : Finset (Fin p.n))
    (hS : IsCl p S) : ∑ node ∈ S, v.x node ≤ 1 := by
  by_cases h : ∃ a ∈ S, v.x a = 1
  · obtain ⟨a, ha, hxa⟩ := h
    have : ∑ node ∈ S, v.x node = v.x a := by
      apply Finset.sum_eq_single a
      · intro b hb hba
        have h1 := adj_le p v hf (hS a ha b hb (Ne.symm hba))
        rcases hf.hx_bin b with h0 | h0 <;> omega
      · intro h; exact absurd ha h
    omega
  · push_neg at h
    have : ∑ node ∈ S, v.x node = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      rcases hf.hx_bin b with h0 | h0
      · exact h0
      · exact absurd h0 (h b hb)
    omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf i _ _
  exact clique_sum p v hf _ (greedy_cl p i)
