/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b-sample_epervier_20261122_122504_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b-sample_epervier_20261122_122504_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The cut I propose is based on the combinatorial structure of the TSP to eliminate fractional solutions more effectively. I will add a cut that prevents the formation of sub-tours by enforcing that any subset of cities must have at least two arcs entering or leaving it, which strengthens the MTZ formulation. This cut is derived from the fundamental property that in any valid tour, there must be a m...
families:   2-cycle elimination; lifted MTZ
labels:     subtour elimination on node sets (size-2 sets); 2-cycle elimination; cut-set constraints for sets of cardinality two; MTZ-based position ordering
techniques: binary variables are nonnegative, so a partial sum is at most the full sum; if the cut sum is below 1 then, with binaries, every arc leaving the pair {a,b} is zero; out-degree 1 at a and b then forces the arcs a->b and b->a to equal 1 (self-loops are zero); a sum of nonnegative binaries with two entries equal to 1 is at least 2, contradicting in-degree exactly 1; if neither city is the depot, MTZ on a->b and b->a gives opposite strict position inequalities, a contradiction; if the depot is in the pair, take the remaining city with maximal MTZ position and follow its unique successor; that successor cannot be a or b because their in-degree is already used up by the 2-cycle, so it lies in the remainder; MTZ along the successor arc strictly raises the position, contradicting maximality
summary:    The cut says that for every pair of cities at least one arc leaves the pair, which rules out a 2-cycle that is closed on itself. The proof assumes the outgoing sum is below 1, deduces that x[a,b] = x[b,a] = 1 from out-degree constraints, and then derives a contradiction from MTZ constraints when the depot is outside the pair, or from a maximal-position remaining city together with in-degree constraints when the depot is inside the pair.
lines:      111 (proof part 99)
prover:     sonnet agent   source: tsp_qwen3-coder-30b-sample_epervier_20261122_122504_sonnet_agent   added: 2026-12-05
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma two_le {n : ℕ} (f : Fin n → ℤ) (h0 : ∀ k, 0 ≤ f k) (b j : Fin n) (hbj : b ≠ j)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- For every 2-element subset S of cities, at least one arc leaves S (sum of x[i,j], i in S, j not in S, is ≥ 1). -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ S : Finset (Fin p.n), S.card = 2 →
    1 ≤ ∑ i ∈ S, ∑ j ∈ (Finset.univ.filter (fun j : Fin p.n => j ∉ S)), v.x i j

private lemma two_le {n : ℕ} (f : Fin n → ℤ) (h0 : ∀ k, 0 ≤ f k) (b j : Fin n) (hbj : b ≠ j)
    (hb : f b = 1) (hj : f j = 1) : 2 ≤ ∑ k, f k := by
  have : ∑ k ∈ ({b, j} : Finset (Fin n)), f k ≤ ∑ k, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => h0 k)
  rw [Finset.sum_pair hbj, hb, hj] at this
  omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf S hS
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
  by_contra hlt
  push_neg at hlt
  have hnn : ∀ i j, 0 ≤ v.x i j := fun i j => by
    rcases hf.hx_bin i j with h | h <;> omega
  rw [Finset.sum_pair hab] at hlt
  have hsa : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin p.n => j ∉ ({a, b} : Finset (Fin p.n))), v.x a j :=
    Finset.sum_nonneg (fun j _ => hnn a j)
  have hsb : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin p.n => j ∉ ({a, b} : Finset (Fin p.n))), v.x b j :=
    Finset.sum_nonneg (fun j _ => hnn b j)
  have hz : ∀ i, (i = a ∨ i = b) → ∀ j, j ≠ a → j ≠ b → v.x i j = 0 := by
    intro i hi j hja hjb
    have hmem : j ∈ Finset.univ.filter (fun j : Fin p.n => j ∉ ({a, b} : Finset (Fin p.n))) := by
      simp [hja, hjb]
    have hle : v.x i j ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin p.n => j ∉ ({a, b} : Finset (Fin p.n))), v.x i j :=
      Finset.single_le_sum (f := fun j => v.x i j) (fun j _ => hnn i j) hmem
    rcases hi with rfl | rfl
    · rcases hf.hx_bin i j with h | h <;> omega
    · rcases hf.hx_bin i j with h | h <;> omega
  have hab1 : v.x a b = 1 := by
    have := hf.hout a
    rw [Finset.sum_eq_single b] at this
    · exact this
    · intro j _ hjb
      by_cases hja : j = a
      · subst hja; exact hf.hx_self j
      · exact hz a (Or.inl rfl) j hja hjb
    · simp
  have hba1 : v.x b a = 1 := by
    have := hf.hout b
    rw [Finset.sum_eq_single a] at this
    · exact this
    · intro j _ hja
      by_cases hjb : j = b
      · subst hjb; exact hf.hx_self j
      · exact hz b (Or.inr rfl) j hja hjb
    · simp
  by_cases hd : a = depot p ∨ b = depot p
  · -- the depot is in S: the other cities are closed under successor
    set T : Finset (Fin p.n) := Finset.univ.filter (fun j => j ≠ a ∧ j ≠ b) with hT
    have hTne : T.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h2 : (Finset.univ : Finset (Fin p.n)) ⊆ {a, b} := by
        intro k _
        by_contra hk
        have : k ∈ T := by simp [hT]; simp at hk; exact hk
        rw [hne] at this; simp at this
      have h4 := Finset.card_le_card h2
      have h3 := p.hn
      have h5 := Finset.card_le_two (a := a) (b := b)
      simp only [Finset.card_univ, Fintype.card_fin] at h4
      omega
    obtain ⟨c, hcT, hmax⟩ := Finset.exists_max_image T v.u hTne
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hcT
    have hcd : c ≠ depot p := by
      rintro rfl; rcases hd with h | h
      · exact hcT.1 h.symm
      · exact hcT.2 h.symm
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun j => v.x c j)
      (by rw [hf.hout c]; exact one_ne_zero)
    have hj1 : v.x c j = 1 := by rcases hf.hx_bin c j with h | h <;> simp_all
    have hjc : j ≠ c := by rintro rfl; have := hf.hx_self j; omega
    have hja : j ≠ a := by
      rintro rfl
      have h6 := two_le (fun i => v.x i j) (fun i => hnn i j) b c (Ne.symm hcT.2) hba1 hj1
      have h7 := hf.hin j
      simp only at h6
      omega
    have hjb : j ≠ b := by
      rintro rfl
      have h6 := two_le (fun i => v.x i j) (fun i => hnn i j) a c (Ne.symm hcT.1) hab1 hj1
      have h7 := hf.hin j
      simp only at h6
      omega
    have hjT : j ∈ T := by simp [hT, hja, hjb]
    have h1 := hmax j hjT
    have hjd : j ≠ depot p := by
      rintro rfl; rcases hd with h | h
      · exact hja h.symm
      · exact hjb h.symm
    have := hf.hmtz c j hcd hjd (Ne.symm hjc)
    rw [hj1] at this
    omega
  · push_neg at hd
    have h1 := hf.hmtz a b hd.1 hd.2 hab
    have h2 := hf.hmtz b a hd.2 hd.1 (Ne.symm hab)
    rw [hab1] at h1
    rw [hba1] at h2
    omega
