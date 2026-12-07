/- LIBRARY LABELS
name:       tsp_sonnet-sample_gelinotte_20261122_115434_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_sonnet-sample_gelinotte_20261122_115434_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Lift the bounds on the position variables u using the depot arcs, and add the 2-cycle cuts. Take an optimal tour with u set to the true positions. If x[1,i]=1, city i is second and u[i]=2. Otherwise u[i]≥3, so u[i] ≥ 3 − x[1,i]. If x[i,1]=1, city i is last and u[i]=n. Otherwise u[i]≤n−1, so u[i] ≤ n−1 + x[i,1]. Both bounds hold for every optimal tour when n≥3. The base model only has 2≤u≤n, so its...
families:   depot position bounds; 2-cycle elimination
labels:     lifted MTZ bounds using depot arcs; 2-cycle elimination (x i j + x j i ≤ 1); MTZ position lower bound u_i ≥ 3 - x_{0i}; MTZ position upper bound u_i ≤ n-1 + x_{i0}
techniques: every node has an outgoing arc, since the binary out-degree sum equals 1 cannot be zero; every node has an incoming arc, since the binary in-degree sum equals 1 cannot be zero; at most one predecessor per node: two incoming arcs would make the in-degree sum at least 2; if the depot arc x_{0i} is 0, the predecessor k of i is a non-depot node, so MTZ gives u_i ≥ u_k + 1 ≥ 3; if x_{i0} is 0, the successor l of i is a non-depot node, so MTZ gives u_i ≤ u_l - 1 ≤ n-1; no self-loops, so the predecessor or successor differs from i; adding the MTZ inequalities for arcs i→j and j→i gives a contradiction when both arcs are used and neither node is the depot; for a 2-cycle through the depot, take a non-depot node m with maximal u other than j; its successor l is neither the depot nor j by uniqueness of the predecessor, so MTZ gives u_l ≥ u_m + 1 against maximality
summary:    The cut gives lifted MTZ bounds 3 - x_{0i} ≤ u_i ≤ n-1 + x_{i0} on non-depot nodes, together with 2-cycle cuts x_ij + x_ji ≤ 1 for i<j. The proof gets a predecessor and a successor for each node from the in- and out-degree equalities and applies the MTZ constraint along that arc to bound u. For 2-cycles between non-depot nodes it adds the two MTZ inequalities, and for a cycle through the depot it uses a maximal-u node to derive a contradiction.
lines:      128 (proof part 115)
prover:     sonnet agent   source: tsp_sonnet-sample_gelinotte_20261122_115434_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma exists_out {p : Params} {v : Vars p} (hf : Feasible p v) (i : Fin p.n)
  lemma exists_in {p : Params} {v : Vars p} (hf : Feasible p v) (j : Fin p.n)
  lemma uniq_in {p : Params} {v : Vars p} (hf : Feasible p v) {a a' b : Fin p.n}
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The lifted bounds on `u` using the depot arcs, and the 2-cycle cuts `x i j + x j i ≤ 1` for `i < j`. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i : Fin p.n, i ≠ depot p → 3 - v.x (depot p) i ≤ v.u i) ∧
  (∀ i : Fin p.n, i ≠ depot p → v.u i ≤ (p.n : ℤ) - 1 + v.x i (depot p)) ∧
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1)

private lemma exists_out {p : Params} {v : Vars p} (hf : Feasible p v) (i : Fin p.n) :
    ∃ l, v.x i l = 1 := by
  by_contra h
  push_neg at h
  have h0 : ∑ j, v.x i j = 0 := Finset.sum_eq_zero (fun j _ => by
    rcases hf.hx_bin i j with h0 | h1
    · exact h0
    · exact absurd h1 (h j))
  have := hf.hout i
  omega

private lemma exists_in {p : Params} {v : Vars p} (hf : Feasible p v) (j : Fin p.n) :
    ∃ k, v.x k j = 1 := by
  by_contra h
  push_neg at h
  have h0 : ∑ i, v.x i j = 0 := Finset.sum_eq_zero (fun i _ => by
    rcases hf.hx_bin i j with h0 | h1
    · exact h0
    · exact absurd h1 (h i))
  have := hf.hin j
  omega

private lemma uniq_in {p : Params} {v : Vars p} (hf : Feasible p v) {a a' b : Fin p.n}
    (h : a ≠ a') (h1 : v.x a b = 1) (h2 : v.x a' b = 1) : False := by
  have hnn : ∀ i, 0 ≤ v.x i b := fun i => by rcases hf.hx_bin i b with h | h <;> omega
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, a'})
    (fun i _ _ => hnn i)
  rw [Finset.sum_pair h] at this
  have := hf.hin b
  omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf
  have hn := p.hn
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    by_contra hlt
    push_neg at hlt
    have h2 := hf.hu_lo i hi
    have hb := hf.hx_bin (depot p) i
    obtain ⟨k, hk⟩ := exists_in hf i
    have hki : k ≠ i := by
      rintro rfl
      have := hf.hx_self k
      omega
    have hkd : k ≠ depot p := by
      rintro rfl
      omega
    have := hf.hmtz k i hkd hi hki
    have := hf.hu_lo k hkd
    rw [hk] at *
    omega
  · intro i hi
    by_contra hlt
    push_neg at hlt
    have h2 := hf.hu_hi i hi
    have hb := hf.hx_bin i (depot p)
    obtain ⟨l, hl⟩ := exists_out hf i
    have hli : i ≠ l := by
      rintro rfl
      have := hf.hx_self i
      omega
    have hld : l ≠ depot p := by
      rintro rfl
      omega
    have := hf.hmtz i l hi hld hli
    have := hf.hu_hi l hld
    rw [hl] at *
    omega
  · intro i j hij
    have hjd : j ≠ depot p := by
      rintro rfl
      simp [Fin.lt_def, depot] at hij
    have hb1 := hf.hx_bin i j
    have hb2 := hf.hx_bin j i
    by_contra hlt
    push_neg at hlt
    have e1 : v.x i j = 1 := by omega
    have e2 : v.x j i = 1 := by omega
    by_cases hid : i = depot p
    · subst hid
      have hne : (Finset.univ.filter (fun k : Fin p.n => k ≠ depot p ∧ k ≠ j)).Nonempty := by
        by_cases h1 : (⟨1, by omega⟩ : Fin p.n) = j
        · refine ⟨⟨2, by omega⟩, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · simp [depot, Fin.ext_iff]
          · intro h; rw [← h1] at h; simp [Fin.ext_iff] at h
        · refine ⟨⟨1, by omega⟩, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by simp [depot, Fin.ext_iff], h1⟩
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (fun k => v.u k) hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      obtain ⟨l, hl⟩ := exists_out hf m
      have hlm : m ≠ l := by
        rintro rfl
        have := hf.hx_self m
        omega
      have hld : l ≠ depot p := by
        rintro rfl
        exact uniq_in hf hm.2 hl e2
      have hlj : l ≠ j := by
        rintro rfl
        exact uniq_in hf hm.1 hl e1
      have h3 := hmax l (by simp [hld, hlj])
      have h4 := hf.hmtz m l hm.1 hld hlm
      rw [hl] at h4
      omega
    · have h1 := hf.hmtz i j hid hjd (ne_of_lt hij)
      have h2 := hf.hmtz j i hjd hid (ne_of_gt hij)
      rw [e1] at h1
      rw [e2] at h2
      omega

end EvoCut.Tsp.CutProof
