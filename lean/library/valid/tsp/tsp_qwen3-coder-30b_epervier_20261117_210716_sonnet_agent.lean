/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_epervier_20261117_210716_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_epervier_20261117_210716_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut combines the strengths of both parents by implementing a novel lifting technique that creates tighter MTZ constraints while preserving the 2-cycle elimination structure. It maintains validity since any feasible integer solution must satisfy both the 2-cycle constraint and the strengthened MTZ inequalities, but the LP relaxation optimum violates it because fractional solutions can satisfy ...
families:   2-cycle elimination; lifted MTZ; depot position bounds
labels:     2-cycle elimination; adaptive (lifted) MTZ subtour elimination; MTZ arc-position bounds
techniques: binary x with x_ij = x_ji = 1 contradicts MTZ ordering for non-depot pairs (u_i + 1 <= u_j and u_j + 1 <= u_i); sum of binaries equal to 1 has exactly one nonzero term, so all others are zero; every node has an in-arc (in-degree sum equals 1), giving a predecessor; depot 2-cycle excluded by picking the non-depot node k with minimal position and using its predecessor; minimal-position choice via Finset.exists_min_image over nodes other than depot and j; case split on x_ij in {0,1}: x_ij=0 uses u bounds 2 <= u_j and u_i <= n, x_ij=1 uses MTZ u_i - u_j <= -1; linear arithmetic (linarith/omega) after casting integer u bounds to reals
summary:    The cut combines the pairwise inequality x_ij + x_ji <= 1 with a strengthened MTZ inequality for non-depot pairs that is tight when x_ij = 1 and slack by the position bounds when x_ij = 0. The proof shows 2-cycles between non-depot nodes violate MTZ, rules out depot 2-cycles by taking the minimum-position node k and its unique predecessor, and handles the MTZ cut by splitting on the binary x_ij and applying the u bounds or the MTZ constraint with linarith.
lines:      90 (proof part 75)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_epervier_20261117_210716_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma other_zero {n : ℕ} (f : Fin n → ℤ) (hb : ∀ i, f i = 0 ∨ f i = 1)
  lemma exists_pred {n : ℕ} (f : Fin n → ℤ) (hb : ∀ i, f i = 0 ∨ f i = 1)
  lemma two_cycle_depot (p : Params) (v : Vars p) (h : Feasible p v) (j : Fin p.n)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The two-cycle cut and the adaptive MTZ cut, both as the Python code adds them. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ i j : Fin p.n, i ≠ j → i ≠ depot p → j ≠ depot p →
    ((v.u i : ℝ) - (v.u j : ℝ)) +
      (((p.n : ℝ) - 1 + (((v.u i : ℝ) - (v.u j : ℝ)) / 2)) * (v.x i j : ℝ))
      ≤ (p.n : ℝ) - 2)

open EvoCut.Tsp in
private lemma other_zero {n : ℕ} (f : Fin n → ℤ) (hb : ∀ i, f i = 0 ∨ f i = 1)
    (hs : ∑ i, f i = 1) (a b : Fin n) (ha : f a = 1) (hab : b ≠ a) : f b = 0 := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
  have h2 : ∑ i ∈ Finset.univ.erase a, f i = 0 := by omega
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => by rcases hb i with h | h <;> omega)).1 h2
  exact h3 b (Finset.mem_erase.2 ⟨hab, Finset.mem_univ _⟩)

private lemma exists_pred {n : ℕ} (f : Fin n → ℤ) (hb : ∀ i, f i = 0 ∨ f i = 1)
    (hs : ∑ i, f i = 1) : ∃ i, f i = 1 := by
  by_contra h
  push_neg at h
  have : ∑ i, f i = 0 := Finset.sum_eq_zero (fun i _ => by
    rcases hb i with h' | h'
    · exact h'
    · exact absurd h' (h i))
  omega

private lemma two_cycle_depot (p : Params) (v : Vars p) (h : Feasible p v) (j : Fin p.n)
    (hj : j ≠ depot p) (h1 : v.x (depot p) j = 1) (h2 : v.x j (depot p) = 1) : False := by
  have hn := p.hn
  obtain ⟨k0, hk0, hk0j⟩ : ∃ k : Fin p.n, k ≠ depot p ∧ k ≠ j := by
    by_cases hj1 : j = ⟨1, by omega⟩
    · exact ⟨⟨2, by omega⟩, by simp [depot, Fin.ext_iff], by rw [hj1]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨1, by omega⟩, by simp [depot, Fin.ext_iff], fun e => hj1 e.symm⟩
  obtain ⟨k, hkS, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun k : Fin p.n => k ≠ depot p ∧ k ≠ j)) v.u ⟨k0, by simp [hk0, hk0j]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkS hmin
  obtain ⟨i, hi⟩ := exists_pred (fun i => v.x i k) (fun i => h.hx_bin i k) (h.hin k)
  have hjk : v.x j k = 0 := other_zero (fun l => v.x j l) (fun l => h.hx_bin j l) (h.hout j)
    (depot p) k h2 hkS.1
  have hdk : v.x (depot p) k = 0 := other_zero (fun l => v.x (depot p) l)
    (fun l => h.hx_bin _ l) (h.hout _) j k h1 hkS.2
  have hik : i ≠ k := fun e => by have := h.hx_self k; subst e; omega
  have hid : i ≠ depot p := fun e => by subst e; omega
  have hij : i ≠ j := fun e => by subst e; omega
  have m1 := h.hmtz i k hid hkS.1 hik
  have m2 := hmin i ⟨hid, hij⟩
  have hi' : v.x i k = 1 := hi
  rw [hi'] at m1
  omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hn := p.hn
  constructor
  · intro i j hij
    by_contra hc
    have hb1 := h.hx_bin i j
    have hb2 := h.hx_bin j i
    have e1 : v.x i j = 1 := by push_neg at hc; omega
    have e2 : v.x j i = 1 := by push_neg at hc; omega
    have hji : j ≠ depot p := fun e => by
      have := Fin.lt_def.1 hij
      simp [depot, Fin.ext_iff] at e; omega
    by_cases hid : i = depot p
    · subst hid; exact two_cycle_depot p v h j hji e1 e2
    · have a := h.hmtz i j hid hji (ne_of_lt hij)
      have b := h.hmtz j i hji hid (ne_of_gt hij)
      rw [e1] at a; rw [e2] at b; omega
  · intro i j hij hi hj
    have a := h.hmtz i j hi hj hij
    have lo := h.hu_lo j hj
    have hu := h.hu_hi i hi
    rcases h.hx_bin i j with e | e
    · rw [e]; push_cast
      have : ((v.u i : ℝ)) ≤ p.n := by exact_mod_cast hu
      have : (2 : ℝ) ≤ v.u j := by exact_mod_cast lo
      linarith
    · rw [e] at a; rw [e]; push_cast
      have : ((v.u i : ℝ)) - v.u j ≤ -1 := by
        have : v.u i - v.u j ≤ -1 := by omega
        exact_mod_cast this
      linarith
