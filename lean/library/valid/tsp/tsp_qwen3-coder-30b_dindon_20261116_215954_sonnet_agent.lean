/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_dindon_20261116_215954_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_dindon_20261116_215954_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This complementary cut combines the best aspects of both parents by introducing a novel lifting mechanism that strengthens the 2-cycle elimination constraints while maintaining the connectivity requirements. Unlike the parents which focus on pairwise 2-cycle prevention, this cut uses a more sophisticated approach that considers the overall tour structure through a combination of direct 2-cycle con...
families:   2-cycle elimination; depot position bounds; lifted MTZ
labels:     2-cycle elimination (subtour of length 2); lifted MTZ bounds; MTZ-type precedence bounds on non-depot arcs
techniques: binary x with sum equal to 1 has exactly one nonzero term (uniqueness of the successor/predecessor); a binary pair x_ij + x_ji > 1 forces both to equal 1; MTZ constraints on arcs i->j and j->i sum to a contradiction for non-depot pairs; depot 2-cycle excluded by taking the non-depot node of maximal MTZ position and following its successor; successor of the max-position node cannot be the depot or j, since those have unique predecessors; MTZ position bounds u_i <= n and u_j >= 2 combined with the MTZ inequality; case split on x_ij in {0,1} then linear arithmetic (omega); pair ordering i<j implies j is not the depot
summary:    The cut adds x_ij + x_ji <= 1 for all i<j and the lifted MTZ bound u_i - u_j + (n-1) x_ij <= n-2 for non-depot i<j. The 2-cycle bound is proved by contradiction: for non-depot pairs the two MTZ inequalities sum to an impossibility, and for depot pairs an argument on the non-depot node with maximal u, using uniqueness of successors/predecessors, gives a contradiction; the lifted bound follows from case analysis on binary x_ij using the u bounds and the MTZ constraint.
lines:      106 (proof part 93)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_dindon_20261116_215954_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma uniq_one {n : ℕ} (f : Fin n → ℤ) (hb : ∀ i, f i = 0 ∨ f i = 1)
  lemma exists_one {n : ℕ} (f : Fin n → ℤ) (hb : ∀ i, f i = 0 ∨ f i = 1)
  lemma no_depot_two_cycle (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.n)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The added constraints: the 2-cycle bounds for every pair `i < j`, and the lifted MTZ-type bounds for every pair of non-depot cities `i < j` (Python `2 ≤ i < j ≤ n`). -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ i j : Fin p.n, i ≠ depot p → i < j →
    v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j ≤ (p.n : ℤ) - 2)

private lemma uniq_one {n : ℕ} (f : Fin n → ℤ) (hb : ∀ i, f i = 0 ∨ f i = 1)
    (hs : ∑ i, f i = 1) (a : Fin n) (ha : f a = 1) (b : Fin n) (hba : b ≠ a) : f b = 0 := by
  have h1 := Finset.add_sum_erase univ f (mem_univ a)
  have h2 : f b ≤ ∑ i ∈ univ.erase a, f i :=
    Finset.single_le_sum (f := f) (fun i _ => by rcases hb i with h | h <;> omega)
      (mem_erase.2 ⟨hba, mem_univ b⟩)
  have h3 : 0 ≤ ∑ i ∈ univ.erase a, f i :=
    Finset.sum_nonneg (fun i _ => by rcases hb i with h | h <;> omega)
  rcases hb b with h | h <;> omega

private lemma exists_one {n : ℕ} (f : Fin n → ℤ) (hb : ∀ i, f i = 0 ∨ f i = 1)
    (hs : ∑ i, f i = 1) : ∃ l, f l = 1 := by
  by_contra h
  push_neg at h
  have : ∑ i, f i = 0 :=
    Finset.sum_eq_zero (fun i _ => by rcases hb i with h' | h'; exact h'; exact absurd h' (h i))
  omega

private lemma no_depot_two_cycle (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.n)
    (hj : j ≠ depot p) (h1 : v.x (depot p) j = 1) (h2 : v.x j (depot p) = 1) : False := by
  have hn := p.hn
  let S : Finset (Fin p.n) := univ.filter (fun k => k ≠ depot p ∧ k ≠ j)
  have hne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hc : S.card = 0 := by rw [hS]; rfl
    have hsub : (univ.filter (fun k : Fin p.n => ¬ (k ≠ depot p ∧ k ≠ j))) ⊆ {depot p, j} := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and, not_and_or, not_not] at hk
      simp only [mem_insert, mem_singleton]
      tauto
    have hc2 := (card_le_card hsub).trans card_le_two
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin p.n)))
      (fun k : Fin p.n => k ≠ depot p ∧ k ≠ j)
    simp only [card_univ, Fintype.card_fin] at this
    change S.card + _ = _ at this
    omega
  obtain ⟨k, hkS, hmax⟩ := Finset.exists_max_image S v.u hne
  have hk : k ≠ depot p ∧ k ≠ j := by simpa [S] using hkS
  obtain ⟨l, hl⟩ := exists_one (fun l => v.x k l) (hf.hx_bin k) (hf.hout k)
  have hl' : v.x k l = 1 := hl
  have hl0 : l ≠ depot p := by
    intro e
    rw [e] at hl'
    have := uniq_one (fun i => v.x i (depot p)) (fun i => hf.hx_bin i (depot p)) (hf.hin _) j h2 k hk.2
    simp only at this; omega
  have hlj : l ≠ j := by
    intro e
    rw [e] at hl'
    have := uniq_one (fun i => v.x i j) (fun i => hf.hx_bin i j) (hf.hin _) (depot p) h1 k hk.1
    simp only at this; omega
  have hlk : l ≠ k := by
    intro e
    rw [e] at hl'
    have := hf.hx_self k; omega
  have hlS : l ∈ S := by simp [S, hl0, hlj]
  have hm := hmax l hlS
  have hmt := hf.hmtz k l hk.1 hl0 (Ne.symm hlk)
  rw [hl'] at hmt
  have hn' : (4 : ℤ) ≤ p.n := by exact_mod_cast hn
  omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hbi := hf.hx_bin i j
    have hbj := hf.hx_bin j i
    by_contra hcon
    have e1 : v.x i j = 1 := by omega
    have e2 : v.x j i = 1 := by omega
    by_cases hi : i = depot p
    · subst hi
      exact no_depot_two_cycle p v hf j (Ne.symm (ne_of_lt hij)) e1 e2
    · have hj : j ≠ depot p := by
        intro h
        subst h
        have h2 : i.val < (depot p).val := hij
        simp [depot] at h2
      have a1 := hf.hmtz i j hi hj (ne_of_lt hij)
      have a2 := hf.hmtz j i hj hi (Ne.symm (ne_of_lt hij))
      rw [e1] at a1; rw [e2] at a2; omega
  · intro i j hi hij
    have hj : j ≠ depot p := by
      intro h
      subst h
      have h2 : i.val < (depot p).val := hij
      simp [depot] at h2
    have hbx := hf.hx_bin i j
    have a1 := hf.hu_hi i hi
    have a2 := hf.hu_lo j hj
    have a3 := hf.hmtz i j hi hj (ne_of_lt hij)
    rcases hbx with h | h <;> rw [h] at a3 ⊢ <;> omega
