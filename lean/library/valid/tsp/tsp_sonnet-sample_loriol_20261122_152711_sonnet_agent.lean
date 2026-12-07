/- LIBRARY LABELS
name:       tsp_sonnet-sample_loriol_20261122_152711_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_sonnet-sample_loriol_20261122_152711_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Add two light families of valid inequalities. (1) 2-cycle elimination: x[i,j] + x[j,i] <= 1 for every pair i<j, valid for n >= 3 because a tour on three or more cities never uses both directions of an edge. The big-M MTZ rows let the LP relaxation put 1/2 on both arcs of a pair, and these rows cut that off. (2) Depot-linked position bounds: u[i] >= 2 + (n-2)·x[i,1], because the city that returns t...
families:   2-cycle elimination; depot position bounds
labels:     2-cycle elimination (x_ij + x_ji <= 1); depot-linked lifted MTZ lower bounds on positions; depot-linked lifted MTZ upper bounds on positions; Desrochers-Laporte lifted MTZ bounds
techniques: a one-hot binary row/column (sum of binaries equal to 1) has exactly one nonzero term, so the sum of x*w equals w at that index; each node has exactly one outgoing and one incoming arc, so the sums of x_jk*u_k and x_jk*u_j over all arcs are both the sum of u; telescoping: the sum over arcs of x_jk*(u_k - u_j) equals 0; arc-wise lower bound x_jk*(u_k - u_j) >= x_jk*c_jk with c = 1 on non-depot arcs from MTZ, u_k - 1 on depot-out arcs, 1 - u_j on depot-in arcs; summing the arc bounds gives n - 2 + u_a - u_i <= 0 when depot->a and i->depot are used (first-city position at most last-city position minus n+2); case split on binary x_i,depot: if 0 use u_i >= 2 bound, if 1 use the key inequality with the first node a and u_a >= 2; 2-cycle between non-depot nodes: both x_ij = x_ji = 1 makes the two MTZ inequalities contradictory; 2-cycle with the depot: x_depot,j = x_j,depot = 1 forces a = i = j in the key inequality, giving n - 2 <= 0, contradicting n >= 3
summary:    The cut forbids 2-cycles x_ij + x_ji <= 1 and tightens MTZ position variables at the depot: u_i >= 2 + (n-2) x_i,depot and u_j <= n - (n-2) x_depot,j, valid when n >= 3. The proof establishes a key inequality n - 2 + u_a - u_i <= 0 for first city a and last city i by summing arc-wise MTZ bounds that telescope to zero over the permutation structure, then derives each cut part by binary case splits using the position bounds, and obtains the 2-cycle bound from MTZ contradictions or the key inequality for depot cycles.
lines:      149 (proof part 133)
prover:     sonnet agent   source: tsp_sonnet-sample_loriol_20261122_152711_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma onehot {m : ℕ} (f : Fin m → ℤ) (hb : ∀ k, f k = 0 ∨ f k = 1)
  lemma onehot_sum {m : ℕ} (f w : Fin m → ℤ) (hb : ∀ k, f k = 0 ∨ f k = 1)
  def cc (p : Params) (v : Vars p) (j k : Fin p.n) : ℤ
  lemma key (p : Params) (v : Vars p) (h : Feasible p v) (a i : Fin p.n)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- The cut: no 2-cycles, plus depot-linked position bounds, all guarded by n ≥ 3 as in the Python code. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  3 ≤ p.n →
    (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
    (∀ i : Fin p.n, i ≠ depot p →
      v.u i ≥ 2 + ((p.n : ℤ) - 2) * v.x i (depot p)) ∧
    (∀ j : Fin p.n, j ≠ depot p →
      v.u j ≤ (p.n : ℤ) - ((p.n : ℤ) - 2) * v.x (depot p) j)

private lemma onehot {m : ℕ} (f : Fin m → ℤ) (hb : ∀ k, f k = 0 ∨ f k = 1)
    (hs : ∑ k, f k = 1) (a : Fin m) (ha : f a = 1) : ∀ k, k ≠ a → f k = 0 := by
  intro k hk
  by_contra hne
  have hk1 : f k = 1 := (hb k).resolve_left hne
  have hle : ∑ l ∈ ({a, k} : Finset (Fin m)), f l ≤ ∑ l, f l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun l _ _ => by rcases hb l with h | h <;> omega)
  rw [Finset.sum_pair hk.symm] at hle
  omega

private lemma onehot_sum {m : ℕ} (f w : Fin m → ℤ) (hb : ∀ k, f k = 0 ∨ f k = 1)
    (hs : ∑ k, f k = 1) (a : Fin m) (ha : f a = 1) : ∑ k, f k * w k = w a := by
  rw [Finset.sum_eq_single a (fun k _ hk => by rw [onehot f hb hs a ha k hk]; simp)
    (fun h => absurd (Finset.mem_univ a) h), ha, one_mul]

private def cc (p : Params) (v : Vars p) (j k : Fin p.n) : ℤ :=
  if j = depot p then v.u k - 1 else if k = depot p then 1 - v.u j else 1

private lemma key (p : Params) (v : Vars p) (h : Feasible p v) (a i : Fin p.n)
    (ha : v.x (depot p) a = 1) (hi : v.x i (depot p) = 1) :
    (p.n : ℤ) - 2 + v.u a - v.u i ≤ 0 := by
  have hn := p.hn
  have hd0 : v.x (depot p) (depot p) = 0 := h.hx_self _
  have htot : ∑ j, ∑ k, v.x j k * (v.u k - v.u j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e1 : ∑ j, ∑ k, v.x j k * v.u k = ∑ k, v.u k := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, h.hin, one_mul]
    have e2 : ∑ j, ∑ k, v.x j k * v.u j = ∑ j, v.u j := by
      simp_rw [← Finset.sum_mul, h.hout, one_mul]
    rw [e1, e2]; ring
  have hpt : ∀ j k, v.x j k * cc p v j k ≤ v.x j k * (v.u k - v.u j) := by
    intro j k
    by_cases hj : j = depot p
    · subst hj; simp [cc, h.hu_depot]
    · by_cases hk : k = depot p
      · subst hk; simp [cc, hj, h.hu_depot]
      · simp only [cc, hj, hk, if_false]
        rcases h.hx_bin j k with hx | hx
        · simp [hx]
        · have hjk : j ≠ k := by
            intro e; subst e; rw [h.hx_self] at hx; omega
          have := h.hmtz j k hj hk hjk
          rw [hx] at this ⊢; linarith
  have hle : ∑ j, ∑ k, v.x j k * cc p v j k ≤ 0 := by
    rw [← htot]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpt j k
  have hrow0 : ∑ k, v.x (depot p) k * cc p v (depot p) k = v.u a - 1 := by
    have : ∀ k, v.x (depot p) k * cc p v (depot p) k = v.x (depot p) k * v.u k - v.x (depot p) k := by
      intro k; simp [cc]; ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, h.hout, onehot_sum _ _ (h.hx_bin _) (h.hout _) a ha]
  have hrow : ∀ j, j ≠ depot p →
      ∑ k, v.x j k * cc p v j k = 1 - v.x j (depot p) * v.u j := by
    intro j hj
    have : ∀ k, v.x j k * cc p v j k
        = v.x j k - (if k = depot p then v.x j (depot p) * v.u j else 0) := by
      intro k
      by_cases hk : k = depot p
      · subst hk; simp [cc, hj]; ring
      · simp [cc, hj, hk]
    simp_rw [this]
    rw [Finset.sum_sub_distrib, h.hout, Finset.sum_ite_eq' Finset.univ (depot p)]
    simp
  have hcol : ∑ j, v.x j (depot p) * v.u j = v.u i :=
    onehot_sum (fun j => v.x j (depot p)) v.u (fun k => h.hx_bin _ _) (h.hin _) i hi
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j => ∑ k, v.x j k * cc p v j k) (Finset.mem_univ (depot p))
  have hcol2 := Finset.add_sum_erase Finset.univ
    (fun j => v.x j (depot p) * v.u j) (Finset.mem_univ (depot p))
  simp only [hd0, zero_mul, zero_add] at hcol2
  have hrest : ∑ j ∈ Finset.univ.erase (depot p), ∑ k, v.x j k * cc p v j k
      = ∑ j ∈ Finset.univ.erase (depot p), (1 - v.x j (depot p) * v.u j) :=
    Finset.sum_congr rfl fun j hj => hrow j (Finset.ne_of_mem_erase hj)
  rw [hrest, Finset.sum_sub_distrib] at hsplit
  have hcol3 : ∑ j ∈ Finset.univ.erase (depot p), v.x j (depot p) * v.u j = v.u i := by
    rw [hcol2]; exact hcol
  rw [hcol3] at hsplit
  simp only [Finset.sum_const, Finset.card_erase_of_mem, Finset.mem_univ, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hsplit
  rw [hrow0] at hsplit
  have hc : ((p.n - 1 : ℕ) : ℤ) = (p.n : ℤ) - 1 := by omega
  rw [hc] at hsplit
  linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hn := p.hn
  intro _
  have hex1 : ∃ a, v.x (depot p) a = 1 := by
    by_contra hne
    push_neg at hne
    have : ∑ k, v.x (depot p) k = 0 :=
      Finset.sum_eq_zero fun k _ => (h.hx_bin _ _).resolve_right (hne k)
    have := h.hout (depot p); omega
  have hex2 : ∃ i, v.x i (depot p) = 1 := by
    by_contra hne
    push_neg at hne
    have : ∑ k, v.x k (depot p) = 0 :=
      Finset.sum_eq_zero fun k _ => (h.hx_bin _ _).resolve_right (hne k)
    have := h.hin (depot p); omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hj : j ≠ depot p := by
      intro e; subst e; simp [depot, Fin.lt_def] at hij
    by_cases hi : i = depot p
    · subst hi
      by_contra hc
      have h1 : v.x (depot p) j = 1 := by
        rcases h.hx_bin (depot p) j with e | e <;> rcases h.hx_bin j (depot p) with f | f <;> omega
      have h2 : v.x j (depot p) = 1 := by
        rcases h.hx_bin (depot p) j with e | e <;> rcases h.hx_bin j (depot p) with f | f <;> omega
      have := key p v h j j h1 h2
      omega
    · have hij' : i ≠ j := ne_of_lt hij
      have m1 := h.hmtz i j hi hj hij'
      have m2 := h.hmtz j i hj hi hij'.symm
      rcases h.hx_bin i j with e | e <;> rcases h.hx_bin j i with f | f <;>
        simp only [e, f] at m1 m2 ⊢ <;> omega
  · intro i hi
    rcases h.hx_bin i (depot p) with e | e
    · have := h.hu_lo i hi; rw [e]; omega
    · obtain ⟨a, ha⟩ := hex1
      have := key p v h a i ha e
      have := h.hu_lo a (by intro q; subst q; rw [h.hx_self] at ha; omega)
      rw [e]; omega
  · intro j hj
    rcases h.hx_bin (depot p) j with e | e
    · have := h.hu_hi j hj; rw [e]; omega
    · obtain ⟨i, hi⟩ := hex2
      have := key p v h j i e hi
      have := h.hu_hi i (by intro q; subst q; rw [h.hx_self] at hi; omega)
      rw [e]; omega
