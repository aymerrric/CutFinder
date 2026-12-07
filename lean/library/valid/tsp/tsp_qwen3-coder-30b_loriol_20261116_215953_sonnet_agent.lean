/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_loriol_20261116_215953_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_loriol_20261116_215953_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This hybrid cut combines the best elements from both parents by preserving the essential 2-cycle elimination constraint while strengthening the MTZ constraints with a more sophisticated coefficient selection. The cut maintains validity since it only uses existing MTZ variables in a new arrangement that prevents 2-cycles and provides tighter bounds on tour positions, helping Gurobi more effectively...
families:   2-cycle elimination; lifted MTZ; degree rows
labels:     2-cycle elimination (subtour elimination of size 2); modified MTZ constraint with lifted x_ij coefficient (n-1) for i<j, i not depot; Desrochers-Laporte lifted MTZ; assignment-based degree constraints (in/out degree equal to 1)
techniques: binary x_ij, x_ji both equal to 1 contradicts the two MTZ inequalities for non-depot pairs; sum of nonnegative integers equal to 1 with one term equal to 1 forces all other terms to 0; depot 2-cycle: removing depot and partner node leaves a sub-assignment on the remaining nodes with row and column sums 1; summing MTZ terms x_kl*(u_k-u_l+1) over the residual node set telescopes to the cardinality, which is positive, contradicting nonpositivity; case split on binary x_ij and substitute into MTZ inequality, then close with linear arithmetic; MTZ position bounds u_i <= n-1 and u_j >= 2 give the lifted inequality when x_ij=1; i<j and i non-depot implies j non-depot because the depot has index 0; residual node set nonempty because n exceeds 2
summary:    The cut states that x_ij + x_ji <= 1 for all i<j, and that u_i - u_j + (n-1)x_ij <= n-2 for i<j with i not the depot. For non-depot pairs the 2-cycle bound follows by case splitting on the binaries and adding the two MTZ inequalities, while the depot 2-cycle is excluded by a counting argument that sums the MTZ terms over the remaining nodes (where the sub-assignment has unit row and column sums) to get a positive quantity bounded by 0; the lifted MTZ bound follows by case splitting on x_ij and using the position bounds on u_i and u_j.
lines:      137 (proof part 124)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_loriol_20261116_215953_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma zero_of_sum_one {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℤ)
  lemma no_two_cycle_depot (p : Params) (v : Vars p) (F : Feasible p v)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The two added families: 2-cycle elimination, and the modified MTZ constraint for i < j, i ≠ depot. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ i j : Fin p.n, i < j → i ≠ depot p →
    v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j ≤ (p.n : ℤ) - 2)

private lemma zero_of_sum_one {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℤ)
    (h0 : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1) (a : ι) (ha : f a = 1) :
    ∀ k, k ≠ a → f k = 0 := by
  intro k hk
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
  have h2 : ∑ i ∈ Finset.univ.erase a, f i = 0 := by omega
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).1 h2 k
    (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)

private lemma no_two_cycle_depot (p : Params) (v : Vars p) (F : Feasible p v)
    (j : Fin p.n) (hj : j ≠ depot p) (h1 : v.x (depot p) j = 1) (h2 : v.x j (depot p) = 1) :
    False := by
  classical
  set d := depot p with hd
  have hnn : ∀ i k, 0 ≤ v.x i k := fun i k => by rcases F.hx_bin i k with h | h <;> omega
  set S : Finset (Fin p.n) := Finset.univ.filter (fun k => k ≠ d ∧ k ≠ j) with hS
  have hmem : ∀ k, k ∈ S ↔ k ≠ d ∧ k ≠ j := fun k => by simp [hS]
  have hxd : ∀ k, k ≠ j → v.x k d = 0 :=
    zero_of_sum_one (fun i => v.x i d) (fun i => hnn i d) (F.hin d) j h2
  have hxj : ∀ k, k ≠ d → v.x k j = 0 :=
    zero_of_sum_one (fun i => v.x i j) (fun i => hnn i j) (F.hin j) d h1
  have hdx : ∀ l, l ≠ j → v.x d l = 0 :=
    zero_of_sum_one (fun i => v.x d i) (fun i => hnn d i) (F.hout d) j h1
  have hjx : ∀ l, l ≠ d → v.x j l = 0 :=
    zero_of_sum_one (fun i => v.x j i) (fun i => hnn j i) (F.hout j) d h2
  have hrow : ∀ k ∈ S, ∑ l ∈ S, v.x k l = 1 := by
    intro k hk
    rw [hmem] at hk
    rw [← F.hout k]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l _ hl
    rw [hmem] at hl
    by_cases hld : l = d
    · subst hld; exact hxd k hk.2
    · have : l = j := by by_contra h; exact hl ⟨hld, h⟩
      subst this; exact hxj k hk.1
  have hcol : ∀ l ∈ S, ∑ k ∈ S, v.x k l = 1 := by
    intro l hl
    rw [hmem] at hl
    rw [← F.hin l]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    rw [hmem] at hk
    by_cases hkd : k = d
    · subst hkd; exact hdx l hl.2
    · have : k = j := by by_contra h; exact hk ⟨hkd, h⟩
      subst this; exact hjx l hl.1
  have hterm : ∀ k ∈ S, ∀ l ∈ S, v.x k l * (v.u k - v.u l + 1) ≤ 0 := by
    intro k hk l hl
    rw [hmem] at hk hl
    rcases F.hx_bin k l with h | h
    · rw [h]; simp
    · have hkl : k ≠ l := by
        intro e; subst e; have := F.hx_self k; omega
      have := F.hmtz k l hk.1 hl.1 hkl
      rw [h] at this ⊢
      have : v.u k - v.u l + 1 ≤ 0 := by omega
      linarith
  have hsum : ∑ k ∈ S, ∑ l ∈ S, v.x k l * (v.u k - v.u l + 1) ≤ 0 :=
    Finset.sum_nonpos (fun k hk => Finset.sum_nonpos (fun l hl => hterm k hk l hl))
  have e1 : ∑ k ∈ S, ∑ l ∈ S, v.x k l * (v.u k - v.u l + 1)
      = ∑ k ∈ S, v.u k - ∑ l ∈ S, v.u l + S.card := by
    have a1 : ∑ k ∈ S, ∑ l ∈ S, v.x k l * v.u k = ∑ k ∈ S, v.u k := by
      apply Finset.sum_congr rfl; intro k hk
      rw [← Finset.sum_mul, hrow k hk, one_mul]
    have a2 : ∑ k ∈ S, ∑ l ∈ S, v.x k l * v.u l = ∑ l ∈ S, v.u l := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l hl
      rw [← Finset.sum_mul, hcol l hl, one_mul]
    have a3 : ∑ k ∈ S, ∑ l ∈ S, v.x k l = S.card := by
      rw [Finset.card_eq_sum_ones]
      push_cast
      apply Finset.sum_congr rfl; intro k hk
      exact hrow k hk
    have : ∀ k l, v.x k l * (v.u k - v.u l + 1) = v.x k l * v.u k - v.x k l * v.u l + v.x k l :=
      fun k l => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, a1, a2, a3]
  have hpos : 0 < S.card := by
    rw [Finset.card_pos]
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsub : (Finset.univ : Finset (Fin p.n)) ⊆ {d, j} := by
      intro k _
      by_contra hk
      have : k ∈ S := by rw [hmem]; simp at hk; exact ⟨hk.1, hk.2⟩
      rw [hne] at this; simp at this
    have := Finset.card_le_card hsub
    have h3 : ({d, j} : Finset (Fin p.n)).card ≤ 2 := Finset.card_le_two
    simp at this
    have := p.hn
    omega
  have : (0 : ℤ) < S.card := by exact_mod_cast hpos
  linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v F
  refine ⟨?_, ?_⟩
  · intro i j hij
    by_cases hi : i = depot p
    · subst hi
      have hj : j ≠ depot p := by intro e; subst e; exact lt_irrefl _ hij
      by_contra hcon
      rcases F.hx_bin (depot p) j with h1 | h1 <;> rcases F.hx_bin j (depot p) with h2 | h2 <;>
        try omega
      exact no_two_cycle_depot p v F j hj h1 h2
    · have hj : j ≠ depot p := by
        intro e; subst e
        have : (depot p).val = 0 := rfl
        have := Fin.lt_def.1 hij; omega
      have a := F.hmtz i j hi hj (ne_of_lt hij)
      have b := F.hmtz j i hj hi (ne_of_gt hij)
      rcases F.hx_bin i j with h1 | h1 <;> rcases F.hx_bin j i with h2 | h2 <;>
        simp only [h1, h2] at a b ⊢ <;> omega
  · intro i j hij hi
    have hj : j ≠ depot p := by
      intro e; subst e
      have : (depot p).val = 0 := rfl
      have := Fin.lt_def.1 hij; omega
    have a := F.hmtz i j hi hj (ne_of_lt hij)
    have hu1 := F.hu_hi i hi
    have hu2 := F.hu_lo j hj
    rcases F.hx_bin i j with h1 | h1 <;> rw [h1] at a ⊢ <;> omega

end EvoCut.Tsp.CutProof
