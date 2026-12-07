/- LIBRARY LABELS
name:       tsp_muse-spark-1.3-contributor-recall_epervier_20261122_152711_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_muse-spark-1.3-contributor-recall_epervier_20261122_152711_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Standard textbook degree argument: for n>2 every tour enters each city once from a predecessor and leaves once to a distinct successor, so the two incident costs at i are at least the minimum of c[k,i]+c[i,j] over distinct k,j != i. This holds for any costs and removes no tour, but the MTZ LP puts x[k,i]=x[i,k]=1 on the single nearest neighbour to get 2*min, i.e. a fractional 2-cycle, violating th...
families:   objective lower bound; 2-cycle elimination; degree rows; lifted MTZ
labels:     node degree lower bound (in-arc plus out-arc cost); 2-cycle elimination; assignment degree constraints (in-degree = out-degree = 1); MTZ subtour elimination
techniques: a tour enters each city exactly once, so the in-sum has exactly one nonzero binary term; a tour leaves each city exactly once, so the out-sum has exactly one nonzero binary term; sum of binaries equal to 1 forces every other term to zero; sum of binaries equal to 1 has a nonzero term (existence of predecessor and successor); no self-loops, so predecessor and successor differ from i; 2-cycle exclusion via MTZ: x_ij = x_ji = 1 contradicts strictly increasing positions; depot case of 2-cycle exclusion: take the max-u node among the others and its successor, which would violate MTZ; collapsing a filtered weighted sum to a single term, then bounding by csInf_le with a nonnegative-cost lower bound
summary:    The cut states that for n > 2 each city's incoming plus outgoing arc cost is at least the minimum of c k i + c i j over distinct k, j different from i. The proof takes the unique predecessor k and successor j of i from the degree-1 constraints, shows k ≠ j by ruling out 2-cycles with MTZ (with a separate depot case via a max-u argument), reduces both sums to c k i + c i j, and concludes with csInf_le, using nonnegative costs for boundedness below.
lines:      132 (proof part 113)
prover:     sonnet agent   source: tsp_muse-spark-1.3-contributor-recall_epervier_20261122_152711_sonnet_agent   added: 2026-11-30
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma eq_zero_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
  lemma exists_one_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
  lemma no2_aux {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma no2 {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
  lemma sum_single {p : Params} (f : Fin p.n → ℝ) (i k : Fin p.n) (hk : k ≠ i)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Minimum of c k i + c i j over distinct k, j, both different from i (the `best` value of the Python code). -/
noncomputable def degBest (p : Params) (i : Fin p.n) : ℝ :=
  sInf {r : ℝ | ∃ k j : Fin p.n, k ≠ i ∧ j ≠ i ∧ k ≠ j ∧ r = p.c k i + p.c i j}

/-- The cut: for n > 2, each city i has incoming plus outgoing arc cost at least `degBest p i`. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  2 < p.n →
    ∀ i : Fin p.n,
      (∑ j ∈ Finset.univ.filter (fun j : Fin p.n => j ≠ i), p.c j i * (v.x j i : ℝ))
        + (∑ j ∈ Finset.univ.filter (fun j : Fin p.n => j ≠ i), p.c i j * (v.x i j : ℝ))
        ≥ degBest p i

private lemma eq_zero_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
    (hsum : ∑ k, f k = 1) {a b : Fin n} (hab : a ≠ b) (ha : f a = 1) : f b = 0 := by
  rcases hbin b with hb | hb
  · exact hb
  · exfalso
    have hnn : ∀ k : Fin n, 0 ≤ f k := fun k => by rcases hbin k with h | h <;> omega
    have hle : ∑ k ∈ ({a, b} : Finset (Fin n)), f k ≤ ∑ k, f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hnn k)
    rw [Finset.sum_pair hab] at hle
    omega

private lemma exists_one_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
    (hsum : ∑ k, f k = 1) : ∃ k, f k = 1 := by
  by_contra hne
  push_neg at hne
  have hzero : ∑ k, f k = 0 := Finset.sum_eq_zero (fun k _ => (hbin k).resolve_right (hne k))
  omega

private lemma no2_aux {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
    (hne : i ≠ j) (hj : j ≠ depot p) (hxij : v.x i j = 1) (hxji : v.x j i = 1) : False := by
  by_cases hi : i = depot p
  · let S : Finset (Fin p.n) := univ.filter (fun k => k ≠ i ∧ k ≠ j)
    have hS : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : (univ : Finset (Fin p.n)) ⊆ {i, j} := by
        intro k _
        by_contra hk
        have hkS : k ∈ S := by
          simp only [mem_insert, mem_singleton, not_or] at hk
          simp only [S, mem_filter, mem_univ, true_and]
          exact hk
        rw [hempty] at hkS
        exact absurd hkS (Finset.notMem_empty k)
      have hcard := Finset.card_le_card hsub
      have htwo : ({i, j} : Finset (Fin p.n)).card ≤ 2 := Finset.card_le_two
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      have := p.hn
      omega
    obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S v.u hS
    have hk : k ≠ i ∧ k ≠ j := by
      simp only [S, mem_filter, mem_univ, true_and] at hkS
      exact hkS
    obtain ⟨l, hl⟩ := exists_one_of_sum_one (h.hx_bin k) (h.hout k)
    have hlk : l ≠ k := by
      intro e
      rw [e] at hl
      have := h.hx_self k
      omega
    have hki : v.x k i = 0 :=
      eq_zero_of_sum_one (f := fun a => v.x a i) (fun a => h.hx_bin a i) (h.hin i)
        (a := j) (b := k) (Ne.symm hk.2) hxji
    have hkj : v.x k j = 0 :=
      eq_zero_of_sum_one (f := fun a => v.x a j) (fun a => h.hx_bin a j) (h.hin j)
        (a := i) (b := k) (Ne.symm hk.1) hxij
    have hli : l ≠ i := by
      intro e
      rw [e] at hl
      omega
    have hlj : l ≠ j := by
      intro e
      rw [e] at hl
      omega
    have hlS : l ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and]
      exact ⟨hli, hlj⟩
    have hmax : v.u l ≤ v.u k := hkmax l hlS
    have hkd : k ≠ depot p := by rw [← hi]; exact hk.1
    have hld : l ≠ depot p := by rw [← hi]; exact hli
    have hm := h.hmtz k l hkd hld (Ne.symm hlk)
    rw [hl] at hm
    omega
  · have h1 := h.hmtz i j hi hj hne
    have h2 := h.hmtz j i hj hi hne.symm
    rw [hxij] at h1
    rw [hxji] at h2
    omega

private lemma no2 {p : Params} {v : Vars p} (h : Feasible p v) (i j : Fin p.n)
    (hxij : v.x i j = 1) (hxji : v.x j i = 1) : False := by
  have hne : i ≠ j := by
    intro e; rw [e] at hxij; have := h.hx_self j; omega
  by_cases hj : j = depot p
  · exact no2_aux h j i hne.symm (by rw [← hj]; exact hne) hxji hxij
  · exact no2_aux h i j hne hj hxij hxji

private lemma sum_single {p : Params} (f : Fin p.n → ℝ) (i k : Fin p.n) (hk : k ≠ i)
    (g : Fin p.n → ℤ) (hg : ∀ m, m ≠ k → g m = 0) (hk1 : g k = 1) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin p.n => m ≠ i), f m * (g m : ℝ) = f k := by
  rw [Finset.sum_eq_single_of_mem k (by simp [hk])]
  · simp [hk1]
  · intro m _ hm; simp [hg m hm]

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h hn i
  obtain ⟨k, hk⟩ := exists_one_of_sum_one (f := fun a => v.x a i) (fun a => h.hx_bin a i) (h.hin i)
  obtain ⟨j, hj⟩ := exists_one_of_sum_one (h.hx_bin i) (h.hout i)
  have hki : k ≠ i := by intro e; rw [e] at hk; have := h.hx_self i; omega
  have hji : j ≠ i := by intro e; rw [e] at hj; have := h.hx_self i; omega
  have hkj : k ≠ j := by intro e; rw [e] at hk; exact no2 h i j hj hk
  have e1 := sum_single (fun m => p.c m i) i k hki (fun m => v.x m i)
    (fun m hm => eq_zero_of_sum_one (f := fun a => v.x a i) (fun a => h.hx_bin a i) (h.hin i)
      (a := k) (b := m) (Ne.symm hm) hk) hk
  have e2 := sum_single (fun m => p.c i m) i j hji (fun m => v.x i m)
    (fun m hm => eq_zero_of_sum_one (h.hx_bin i) (h.hout i) (a := j) (b := m) (Ne.symm hm) hj) hj
  rw [e1, e2]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨a, b, -, -, -, rfl⟩
    exact add_nonneg (p.hc_nn _ _) (p.hc_nn _ _)
  · exact ⟨k, j, hki, hji, hkj, rfl⟩

end EvoCut.Tsp.CutProof
