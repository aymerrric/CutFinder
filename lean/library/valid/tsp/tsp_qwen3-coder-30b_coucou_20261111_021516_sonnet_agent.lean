/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_coucou_20261111_021516_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_coucou_20261111_021516_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This complementary cut merges the strengths of both parents by implementing a hybrid approach that maintains the efficient 2-cycle elimination from parent 2 while introducing a novel lifting technique for 3-subsets. Unlike parent 1's direct 3-subset constraints, this cut uses a more sophisticated lifting mechanism that strengthens the connectivity constraint without creating excessive complexity. ...
families:   2-cycle elimination; subtour on 3 nodes; degree rows; lifted MTZ
labels:     2-cycle elimination; lifted subtour elimination on 3-node subsets (depot-lifted); degree-based arc packing on small node sets; MTZ-based subtour elimination
techniques: binary arc variables lie in [0,1]; MTZ positions strictly increase along an used non-depot arc (u_i + 1 <= u_j when x_ij = 1); 2-cycle between non-depot nodes forces u_i < u_j and u_j < i, a contradiction; 2-cycle through the depot excluded by taking the non-depot successor with maximal position and following its outgoing arc; sum of outgoing binaries equal to 1 gives x_ij + x_ik <= 1 for distinct j,k; sum of incoming binaries equal to 1 gives x_ij + x_kj <= 1 for distinct i,k; three non-depot nodes: six arcs sum to at most 2 via out-degree pairs and MTZ ordering exclusion of 3-cycles; case split on which of the three nodes is the depot, then reduce the lifted right-hand side by simp and linear arithmetic
summary:    The cut states that x_ij + x_ji <= 1 for every pair, and that for every 3-subset the arc sum is at most 2 plus the depot-touching arcs minus the depot self-loops. The proof derives x in [0,1], out/in-degree pair bounds and MTZ position ordering from feasibility, rules out 2-cycles and 3-cycles among non-depot nodes, handles the depot cases by splitting on which node is the depot, and finishes by expanding the six arcs of the 3-subset and applying linear arithmetic.
lines:      183 (proof part 164)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_coucou_20261111_021516_sonnet_agent   added: 2026-12-06
lemmas:
  def subsetArcs {n : ℕ} (s : Finset (Fin n)) : Finset (Fin n × Fin n)
  def Cut (p : Params) (v : Vars p) : Prop
  lemma x_nn (h : Feasible p v) (i j : Fin p.n) : 0 ≤ v.x i j
  lemma x_le (h : Feasible p v) (i j : Fin p.n) : v.x i j ≤ 1
  lemma ord (h : Feasible p v) {i j : Fin p.n} (hi : i ≠ depot p) (hj : j ≠ depot p)
  lemma out_pair (h : Feasible p v) {i j k : Fin p.n} (hjk : j ≠ k)
  lemma in_pair (h : Feasible p v) {i j k : Fin p.n} (hik : i ≠ k)
  lemma pair_nd (h : Feasible p v) {i j : Fin p.n} (hi : i ≠ depot p) (hj : j ≠ depot p)
  lemma pair_d (h : Feasible p v) {j : Fin p.n} (hj : j ≠ depot p)
  lemma tri (h : Feasible p v) {a b c : Fin p.n} (ha : a ≠ depot p) (hb : b ≠ depot p)
  lemma subsetArcs_eq {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
  lemma six (h : Feasible p v) {a b c : Fin p.n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Ordered pairs of distinct elements of `s`: the arcs `(i, j)` of the model inside the subset. -/
def subsetArcs {n : ℕ} (s : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (s ×ˢ s).filter (fun q => q.1 ≠ q.2)

/-- The cut: 2-cycle elimination for every pair `i < j`, and the lifted constraint for every 3-subset. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → v.x i j + v.x j i ≤ 1) ∧
  (∀ s : Finset (Fin p.n), s.card = 3 →
    (∑ q ∈ subsetArcs s, v.x q.1 q.2) ≤
      2 + (∑ q ∈ (subsetArcs s).filter (fun q => q.1 = depot p ∨ q.2 = depot p), v.x q.1 q.2)
        - (∑ q ∈ (subsetArcs s).filter (fun q => q.1 = depot p ∧ q.2 = depot p), v.x q.1 q.2))

section
variable {p : Params} {v : Vars p}

private lemma x_nn (h : Feasible p v) (i j : Fin p.n) : 0 ≤ v.x i j := by
  rcases h.hx_bin i j with e | e <;> omega

private lemma x_le (h : Feasible p v) (i j : Fin p.n) : v.x i j ≤ 1 := by
  rcases h.hx_bin i j with e | e <;> omega

private lemma ord (h : Feasible p v) {i j : Fin p.n} (hi : i ≠ depot p) (hj : j ≠ depot p)
    (hij : i ≠ j) (e : v.x i j = 1) : v.u i + 1 ≤ v.u j := by
  have := h.hmtz i j hi hj hij
  rw [e] at this
  linarith

private lemma out_pair (h : Feasible p v) {i j k : Fin p.n} (hjk : j ≠ k) :
    v.x i j + v.x i k ≤ 1 := by
  have h1 : ∑ m ∈ ({j, k} : Finset (Fin p.n)), v.x i m ≤ ∑ m : Fin p.n, v.x i m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun m _ _ => x_nn h i m)
  rw [h.hout i, Finset.sum_pair hjk] at h1
  exact h1

private lemma in_pair (h : Feasible p v) {i j k : Fin p.n} (hik : i ≠ k) :
    v.x i j + v.x k j ≤ 1 := by
  have h1 : ∑ m ∈ ({i, k} : Finset (Fin p.n)), v.x m j ≤ ∑ m : Fin p.n, v.x m j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun m _ _ => x_nn h m j)
  rw [h.hin j, Finset.sum_pair hik] at h1
  exact h1

private lemma pair_nd (h : Feasible p v) {i j : Fin p.n} (hi : i ≠ depot p) (hj : j ≠ depot p)
    (hij : i ≠ j) : v.x i j + v.x j i ≤ 1 := by
  by_contra hc
  have e1 : v.x i j = 1 := by have := x_le h i j; have := x_le h j i; omega
  have e2 : v.x j i = 1 := by have := x_le h i j; have := x_le h j i; omega
  have := ord h hi hj hij e1
  have := ord h hj hi hij.symm e2
  omega

private lemma pair_d (h : Feasible p v) {j : Fin p.n} (hj : j ≠ depot p) :
    v.x (depot p) j + v.x j (depot p) ≤ 1 := by
  by_contra hc
  have e1 : v.x (depot p) j = 1 := by have := x_le h (depot p) j; have := x_le h j (depot p); omega
  have e2 : v.x j (depot p) = 1 := by have := x_le h (depot p) j; have := x_le h j (depot p); omega
  have hne : (Finset.univ.filter (fun k : Fin p.n => k ≠ depot p ∧ k ≠ j)).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    have hsub : (Finset.univ : Finset (Fin p.n)) ⊆ {depot p, j} := by
      intro k _
      by_contra hk
      have : k ∈ Finset.univ.filter (fun k : Fin p.n => k ≠ depot p ∧ k ≠ j) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [not_or] using hk
      rw [hn] at this
      simp at this
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_le_two (a := depot p) (b := j)
    have h3 := p.hn
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image _ v.u hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  obtain ⟨hkd, hkj⟩ := hk
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun m => v.x k m) (by rw [h.hout k]; exact one_ne_zero)
  have hm1 : v.x k m = 1 := by rcases h.hx_bin k m with e | e <;> simp_all
  have hmk : m ≠ k := by rintro rfl; have := h.hx_self m; omega
  have hmd : m ≠ depot p := by
    rintro rfl
    have := in_pair h (j := depot p) (i := j) (k := k) (Ne.symm hkj)
    have := x_nn h k (depot p)
    omega
  have hmj : m ≠ j := by
    rintro rfl
    have := in_pair h (j := m) (i := depot p) (k := k) (Ne.symm hkd)
    have := x_nn h k m
    omega
  have h1 := ord h hkd hmd (Ne.symm hmk) hm1
  have h2 := hmax m (by simp [hmd, hmj])
  omega

private lemma tri (h : Feasible p v) {a b c : Fin p.n} (ha : a ≠ depot p) (hb : b ≠ depot p)
    (hc : c ≠ depot p) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    v.x a b + v.x a c + v.x b a + v.x b c + v.x c a + v.x c b ≤ 2 := by
  have h1 := out_pair (i := a) (j := b) (k := c) h hbc
  have h2 := out_pair (i := b) (j := a) (k := c) h hac
  have h3 := out_pair (i := c) (j := a) (k := b) h hab
  have e1 := ord h ha hb hab
  have e2 := ord h ha hc hac
  have e3 := ord h hb ha hab.symm
  have e4 := ord h hb hc hbc
  have e5 := ord h hc ha hac.symm
  have e6 := ord h hc hb hbc.symm
  have := h.hx_bin a b; have := h.hx_bin a c; have := h.hx_bin b a
  have := h.hx_bin b c; have := h.hx_bin c a; have := h.hx_bin c b
  omega

/-- The six arcs of a 3-subset, and the touching part. -/
private lemma subsetArcs_eq {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    subsetArcs ({a, b, c} : Finset (Fin n)) =
      {(a, b), (a, c), (b, a), (b, c), (c, a), (c, b)} := by
  ext ⟨x, y⟩
  simp only [subsetArcs, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx | hx | hx, hy | hy | hy⟩, hne⟩ <;> subst hx <;> subst hy <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp_all [Ne.symm]

end

private lemma six (h : Feasible p v) {a b c : Fin p.n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    v.x a b + v.x a c + v.x b a + v.x b c + v.x c a + v.x c b ≤
      2 + ((if a = depot p ∨ b = depot p then v.x a b else 0) +
        (if a = depot p ∨ c = depot p then v.x a c else 0) +
        (if b = depot p ∨ a = depot p then v.x b a else 0) +
        (if b = depot p ∨ c = depot p then v.x b c else 0) +
        (if c = depot p ∨ a = depot p then v.x c a else 0) +
        (if c = depot p ∨ b = depot p then v.x c b else 0)) := by
  have := x_nn h a b; have := x_nn h a c; have := x_nn h b a
  have := x_nn h b c; have := x_nn h c a; have := x_nn h c b
  have := x_le h a b; have := x_le h a c; have := x_le h b a
  have := x_le h b c; have := x_le h c a; have := x_le h c b
  by_cases ha : a = depot p
  · subst ha
    simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    omega
  by_cases hb : b = depot p
  · subst hb
    simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    omega
  by_cases hc : c = depot p
  · subst hc
    simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    omega
  simp only [ha, hb, hc, or_self, if_false]
  have := tri h ha hb hc hab hac hbc
  omega

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hjd : j ≠ depot p := by
      intro e; subst e; simp [Fin.lt_def, depot] at hij
    by_cases hid : i = depot p
    · subst hid; exact pair_d h hjd
    · exact pair_nd h hid hjd (ne_of_lt hij)
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs
    rw [subsetArcs_eq hab hac hbc]
    have h0 : ∑ q ∈ ({(a, b), (a, c), (b, a), (b, c), (c, a), (c, b)} :
        Finset (Fin p.n × Fin p.n)).filter (fun q => q.1 = depot p ∧ q.2 = depot p),
        v.x q.1 q.2 = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hq
      obtain ⟨hq1, hq2, hq3⟩ := hq
      rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
    rw [h0, Finset.sum_filter]
    have := six h hab hac hbc
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Finset.sum_singleton, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, and_false, or_false,
      false_or, not_false_eq_true, and_self, false_and]
    linarith
