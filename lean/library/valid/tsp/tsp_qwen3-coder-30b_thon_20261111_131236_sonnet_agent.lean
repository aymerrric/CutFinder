/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_thon_20261111_131236_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_thon_20261111_131236_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut builds on the hybrid approach by strengthening the degree-based lifting with a more sophisticated constraint that considers the total number of edges incident to each city in the fractional solution, while maintaining the 2-cycle elimination. The new constraint is valid because it removes fractional points that would otherwise be feasible under simpler constraints, and should help the sol...
families:   2-cycle elimination
labels:     2-cycle elimination (subtour elimination on node pairs); enhanced lifted 2-cycle constraint with out-degree term; degree-lifted 2-cycle inequality
techniques: binary arc variables are nonnegative; sum of nonnegative binaries over a subset is at most the full sum, so two distinct arcs with out/in-degree 1 cannot both be 1 alongside another; MTZ positions strictly increase along an arc, so x_ij = x_ji = 1 between two non-depot nodes gives a contradiction; depot 2-cycle case: if x_dj = x_ji = 1 then all other arcs at d and j vanish, leaving the remaining nodes forming a closed subsystem; telescoping sum of x_ik*(u_k - u_i) over the remaining node set S equals zero because in/out-degrees are 1; MTZ lower bound x_ik <= x_ik*(u_k - u_i) gives |S| <= 0, contradicting S nonempty; out-degree of every city equals 1 (self-loop is 0), so the lifting term (deg - 2)/5 equals -1/5; linear arithmetic: x_ij + x_ji <= 1 implies x_ij + x_ji <= 1 + 1/5
summary:    The cut states that x_ij + x_ji <= 1 for all pairs and that x_ij + x_ji <= 1 - (outdeg(i) - 2)/5, which in any feasible tour is a weaker bound since outdeg(i) = 1. The proof establishes 2-cycle elimination by MTZ contradiction for non-depot pairs and by a telescoping MTZ argument on the remaining nodes for depot pairs, then shows out-degree is 1 and closes the lifted inequality with linarith.
lines:      174 (proof part 157)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_thon_20261111_131236_sonnet_agent   added: 2026-12-06
lemmas:
  def degreeOut (p : Params) (v : Vars p) (i : Fin p.n) : ℝ
  def Cut (p : Params) (v : Vars p) : Prop
  lemma pair_le {n : ℕ} (f : Fin n → ℤ) (hf : ∀ k, 0 ≤ f k) (i j : Fin n) (h : i ≠ j)
  lemma bin_nn {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma two_nd {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma two_depot {p : Params} {v : Vars p} (h : Feasible p v) (j : Fin p.n)
  lemma two_cycle {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma deg_one {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Out-degree of city `i` in the model, summing `x i j` over `j ≠ i`, as a real number. -/
def degreeOut (p : Params) (v : Vars p) (i : Fin p.n) : ℝ :=
  ∑ j ∈ (Finset.univ.filter (fun j : Fin p.n => i ≠ j)), (v.x i j : ℝ)

/-- The cut: 2-cycle elimination for `i < j`, and the "enhanced lifting" constraints for all `i ≠ j`. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → (v.x i j : ℝ) + (v.x j i : ℝ) ≤ 1) ∧
  (∀ i j : Fin p.n, i ≠ j →
    (v.x i j : ℝ) + (v.x j i : ℝ) ≤ 1 - (degreeOut p v i - 2) * (1 / 5 : ℝ))

open EvoCut.Tsp in
private lemma pair_le {n : ℕ} (f : Fin n → ℤ) (hf : ∀ k, 0 ≤ f k) (i j : Fin n) (h : i ≠ j) :
    f i + f j ≤ ∑ k, f k := by
  rw [← Finset.sum_pair h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hf k)

open EvoCut.Tsp in
private lemma bin_nn {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n) :
    0 ≤ v.x i j := by
  rcases h.hx_bin i j with h | h <;> omega

open EvoCut.Tsp in
private lemma two_nd {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
    (hi : i ≠ depot p) (hj : j ≠ depot p) (hij : i ≠ j) : v.x i j + v.x j i ≤ 1 := by
  have h1 := h.hmtz i j hi hj hij
  have h2 := h.hmtz j i hj hi hij.symm
  have hn : (0 : ℤ) < p.n := by have := p.hn; omega
  rcases h.hx_bin i j with a | a <;> rcases h.hx_bin j i with b | b <;> rw [a] at h1 ⊢ <;>
    rw [b] at h2 ⊢ <;> omega

open EvoCut.Tsp in
private lemma two_depot {p : Params} {v : Vars p} (h : Feasible p v) (j : Fin p.n)
    (hj : j ≠ depot p) : v.x (depot p) j + v.x j (depot p) ≤ 1 := by
  by_contra hcon
  set d := depot p with hd
  have a : v.x d j = 1 := by
    rcases h.hx_bin d j with a | a <;> rcases h.hx_bin j d with b | b <;> omega
  have b : v.x j d = 1 := by
    rcases h.hx_bin d j with a | a <;> rcases h.hx_bin j d with b | b <;> omega
  have hjd : j ≠ d := hj
  have hdj : d ≠ j := hj.symm
  let S : Finset (Fin p.n) := Finset.univ.filter (fun k => k ≠ d ∧ k ≠ j)
  have hS : ∀ k, k ∈ S ↔ k ≠ d ∧ k ≠ j := by intro k; simp [S]
  have xid : ∀ i, i ≠ j → v.x i d = 0 := by
    intro i hi
    have := pair_le (fun i => v.x i d) (fun k => bin_nn h k d) i j hi
    have := h.hin d
    have := bin_nn h i d
    simp only at *
    omega
  have xij : ∀ i, i ≠ d → v.x i j = 0 := by
    intro i hi
    have := pair_le (fun i => v.x i j) (fun k => bin_nn h k j) i d hi
    have := h.hin j
    have := bin_nn h i j
    simp only at *
    omega
  have xdk : ∀ k, k ≠ j → v.x d k = 0 := by
    intro k hk
    have := pair_le (fun k => v.x d k) (fun k => bin_nn h d k) k j hk
    have := h.hout d
    have := bin_nn h d k
    simp only at *
    omega
  have xjk : ∀ k, k ≠ d → v.x j k = 0 := by
    intro k hk
    have := pair_le (fun k => v.x j k) (fun k => bin_nn h j k) k d hk
    have := h.hout j
    have := bin_nn h j k
    simp only at *
    omega
  have Sout : ∀ i ∈ S, ∑ k ∈ S, v.x i k = 1 := by
    intro i hi
    rw [hS] at hi
    rw [← h.hout i]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    rw [hS] at hk
    by_cases hkd : k = d
    · subst hkd; exact xid i hi.2
    · by_cases hkj : k = j
      · subst hkj; exact xij i hi.1
      · exact absurd ⟨hkd, hkj⟩ hk
  have Sin : ∀ k ∈ S, ∑ i ∈ S, v.x i k = 1 := by
    intro k hk
    rw [hS] at hk
    rw [← h.hin k]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [hS] at hi
    by_cases hid : i = d
    · subst hid; exact xdk k hk.2
    · by_cases hij : i = j
      · subst hij; exact xjk k hk.1
      · exact absurd ⟨hid, hij⟩ hi
  have tele : ∑ i ∈ S, ∑ k ∈ S, v.x i k * (v.u k - v.u i) = 0 := by
    have e : ∀ i ∈ S, ∑ k ∈ S, v.x i k * (v.u k - v.u i)
        = (∑ k ∈ S, v.x i k * v.u k) - v.u i := by
      intro i hi
      have : ∑ k ∈ S, v.x i k * (v.u k - v.u i)
          = (∑ k ∈ S, v.x i k * v.u k) - (∑ k ∈ S, v.x i k) * v.u i := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [this, Sout i hi]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_comm]
    have : ∑ k ∈ S, ∑ i ∈ S, v.x i k * v.u k = ∑ k ∈ S, v.u k := by
      apply Finset.sum_congr rfl; intro k hk
      rw [← Finset.sum_mul, Sin k hk]; ring
    rw [this]; ring
  have lb : ∀ i ∈ S, ∀ k ∈ S, v.x i k ≤ v.x i k * (v.u k - v.u i) := by
    intro i hi k hk
    rw [hS] at hi hk
    by_cases hik : i = k
    · subst hik; rw [h.hx_self]; simp
    · rcases h.hx_bin i k with c | c
      · rw [c]; simp
      · have := h.hmtz i k hi.1 hk.1 hik
        rw [c] at this ⊢
        have hn : (0 : ℤ) < p.n := by have := p.hn; omega
        omega
  have sumge : ∑ i ∈ S, ∑ k ∈ S, v.x i k ≤ ∑ i ∈ S, ∑ k ∈ S, v.x i k * (v.u k - v.u i) :=
    Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun k hk => lb i hi k hk))
  have sumeq : ∑ i ∈ S, ∑ k ∈ S, v.x i k = S.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro i hi; simpa using Sout i hi
  have hne : S.Nonempty := by
    have hc : ({d, j} : Finset (Fin p.n)).card < (Finset.univ : Finset (Fin p.n)).card := by
      have := Finset.card_le_two (a := d) (b := j)
      have := p.hn
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨k, by rw [hS]; simp at hk; exact ⟨hk.1, hk.2⟩⟩
  have : (1 : ℤ) ≤ S.card := by exact_mod_cast hne.card_pos
  omega

open EvoCut.Tsp in
private lemma two_cycle {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
    (hij : i ≠ j) : v.x i j + v.x j i ≤ 1 := by
  by_cases hi : i = depot p
  · subst hi; exact two_depot h j hij.symm
  · by_cases hj : j = depot p
    · subst hj; have := two_depot h i hij; omega
    · exact two_nd h i j hi hj hij

open EvoCut.Tsp in
private lemma deg_one {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n) :
    degreeOut p v i = 1 := by
  unfold degreeOut
  have : ∑ j ∈ (Finset.univ.filter (fun j : Fin p.n => i ≠ j)), v.x i j = 1 := by
    rw [← h.hout i]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hk
    simp at hk; subst hk; exact h.hx_self _
  exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have h' : EvoCut.Tsp.Feasible p v := h
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · exact_mod_cast two_cycle h' i j hij.ne
  · have := two_cycle h' i j hij
    have h2 : (v.x i j : ℝ) + (v.x j i : ℝ) ≤ 1 := by exact_mod_cast this
    rw [deg_one h']
    linarith

end EvoCut.Tsp.CutProof
