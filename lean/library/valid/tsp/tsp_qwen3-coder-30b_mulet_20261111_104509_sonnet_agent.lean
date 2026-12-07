/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b_mulet_20261111_104509_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b_mulet_20261111_104509_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut combines the best aspects of both parents by creating a hybrid connectivity constraint that uses MTZ strengthening for subset validation while maintaining the computational efficiency of 2-cycle elimination. It leverages parent 1's approach to prevent 2-cycles and parent 2's MTZ-based lifting technique, but introduces a novel dynamic subset selection strategy that adapts to instance size....
families:   2-cycle elimination; degree rows
labels:     2-cycle elimination; MTZ-based connectivity cut on 2-element subsets; subtour elimination on node sets (size-2 subsets); in/out-degree flow balance on subsets
techniques: MTZ positions strictly increase along arcs, so x_ab = x_ba = 1 between two non-depot cities gives contradictory position inequalities; depot 2-cycle impossible: pick the non-depot city outside {depot, b} with maximal MTZ position, its successor must be outside {depot, b} with a strictly larger position, contradiction; a city has exactly one outgoing arc, so some x c j = 1 exists; two arcs entering the same node cannot both be 1 (in-degree equals 1); binary variables are nonnegative, so a subset sum is at most the full sum; sum over complement equals total sum minus sum over subset; in-degree and out-degree equal 1 turn the subset cut into a linear identity in x_ab and x_ba; 2-cycle bound x_ab + x_ba <= 1 closes the size-2 subset inequality by linear arithmetic
summary:    The cut forbids 2-cycles between non-depot cities and, for each pair {a,b}, bounds arcs entering the pair minus the MTZ-style slack by arcs leaving the pair. The proof first establishes x_ab + x_ba <= 1 via MTZ inequalities (and a max-position argument when the depot is involved), then rewrites complement sums using in/out-degree equalities so the pair inequality reduces to that 2-cycle bound by linear arithmetic.
lines:      129 (proof part 104)
prover:     sonnet agent   source: tsp_qwen3-coder-30b_mulet_20261111_104509_sonnet_agent   added: 2026-12-06
lemmas:
  def maxSubsetSize (p : Params) : ℕ := max 2 (min (p.n / 3) 12)
  def Cut (p : Params) (v : Vars p) : Prop
  lemma x_nn {p : Params} {v : Vars p} (hv : Feasible p v) (i j : Fin p.n) : 0 ≤ v.x i j
  lemma pair_in {p : Params} {v : Vars p} (hv : Feasible p v) {i i' : Fin p.n} (h : i ≠ i')
  lemma depot_no_two {p : Params} {v : Vars p} (hv : Feasible p v) (b : Fin p.n)
  lemma two_cycle {p : Params} {v : Vars p} (hv : Feasible p v) {a b : Fin p.n}
  lemma sum_not_mem {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℤ)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Dynamic subset-size limit used by the Python code: `max(2, min(n // 3, 12))`. -/
def maxSubsetSize (p : Params) : ℕ := max 2 (min (p.n / 3) 12)

/-- The cut: 2-cycle elimination between non-depot cities, plus the "MTZ connectivity" constraint on every 2-element subset S (depot included). -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i j : Fin p.n, i < j → i ≠ depot p → j ≠ depot p →
    v.x i j + v.x j i ≤ 1) ∧
  (∀ a b : Fin p.n, a < b →
    ({a, b} : Finset (Fin p.n)).card ≤ maxSubsetSize p →
    (∑ i ∈ (Finset.univ.filter (fun i : Fin p.n => i ∉ ({a, b} : Finset (Fin p.n)))),
        ∑ j ∈ ({a, b} : Finset (Fin p.n)), v.x i j)
      - (((({a, b} : Finset (Fin p.n)).card : ℤ) - 1) *
        (1 - ∑ i ∈ ({a, b} : Finset (Fin p.n)),
              ∑ j ∈ ({a, b} : Finset (Fin p.n)), if i ≠ j then v.x i j else 0))
      ≤
    ∑ i ∈ ({a, b} : Finset (Fin p.n)),
      ∑ j ∈ (Finset.univ.filter (fun j : Fin p.n => j ∉ ({a, b} : Finset (Fin p.n)))), v.x i j)

private lemma x_nn {p : Params} {v : Vars p} (hv : Feasible p v) (i j : Fin p.n) : 0 ≤ v.x i j := by
  rcases hv.hx_bin i j with h | h <;> omega

private lemma pair_in {p : Params} {v : Vars p} (hv : Feasible p v) {i i' : Fin p.n} (h : i ≠ i')
    (j : Fin p.n) : v.x i j + v.x i' j ≤ 1 := by
  have h1 := hv.hin j
  have h2 : ∑ k ∈ ({i, i'} : Finset (Fin p.n)), v.x k j ≤ ∑ k : Fin p.n, v.x k j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => x_nn hv k j)
  rw [Finset.sum_pair h] at h2
  omega

private lemma depot_no_two {p : Params} {v : Vars p} (hv : Feasible p v) (b : Fin p.n)
    (hb : b ≠ depot p) (h1 : v.x (depot p) b = 1) (h2 : v.x b (depot p) = 1) : False := by
  set d := depot p with hd
  have hR : ∃ c : Fin p.n, c ∉ ({d, b} : Finset (Fin p.n)) := by
    by_contra hcon
    push_neg at hcon
    have hsub : (Finset.univ : Finset (Fin p.n)) ⊆ {d, b} := fun c _ => hcon c
    have := Finset.card_le_card hsub
    have h3 := Finset.card_le_two (a := d) (b := b)
    have h4 := p.hn
    simp at this
    omega
  obtain ⟨c0, hc0⟩ := hR
  have hne : (Finset.univ.filter (fun c : Fin p.n => c ∉ ({d, b} : Finset (Fin p.n)))).Nonempty :=
    ⟨c0, by simpa using hc0⟩
  obtain ⟨c, hcR, hcmax⟩ := Finset.exists_max_image _ v.u hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hcR
  obtain ⟨hcd, hcb⟩ := hcR
  have hex : ∃ j, v.x c j = 1 := by
    by_contra hcon
    push_neg at hcon
    have : ∑ j, v.x c j = 0 := Finset.sum_eq_zero (fun j _ => by
      rcases hv.hx_bin c j with h | h
      · exact h
      · exact absurd h (hcon j))
    have := hv.hout c
    omega
  obtain ⟨j, hj⟩ := hex
  have hjd : j ≠ d := by
    intro h
    rw [h] at hj
    have := pair_in hv (i := c) (i' := b) hcb d
    omega
  have hjb : j ≠ b := by
    intro h
    rw [h] at hj
    have := pair_in hv (i := c) (i' := d) hcd b
    omega
  have hjc : j ≠ c := by
    rintro rfl
    have := hv.hx_self j
    omega
  have hle := hcmax j (by simp [Finset.mem_filter, hjd, hjb])
  have hm := hv.hmtz c j hcd hjd (Ne.symm hjc)
  rw [hj] at hm
  omega

private lemma two_cycle {p : Params} {v : Vars p} (hv : Feasible p v) {a b : Fin p.n}
    (hab : a ≠ b) : v.x a b + v.x b a ≤ 1 := by
  by_contra hcon
  have hab1 : v.x a b = 1 := by
    rcases hv.hx_bin a b with h | h <;> rcases hv.hx_bin b a with h' | h' <;> omega
  have hba1 : v.x b a = 1 := by
    rcases hv.hx_bin a b with h | h <;> rcases hv.hx_bin b a with h' | h' <;> omega
  by_cases ha : a = depot p
  · subst ha
    exact depot_no_two hv b (Ne.symm hab) hab1 hba1
  by_cases hb : b = depot p
  · subst hb
    exact depot_no_two hv a ha hba1 hab1
  have h1 := hv.hmtz a b ha hb hab
  have h2 := hv.hmtz b a hb ha (Ne.symm hab)
  have hn := p.hn
  rw [hab1] at h1
  rw [hba1] at h2
  omega

private lemma sum_not_mem {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℤ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S), f i = ∑ i, f i - ∑ i ∈ S, f i := by
  have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ S) f
  have h2 : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext; simp
  rw [h2] at this
  linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hv
  have hv : Feasible p v := hv
  refine ⟨?_, ?_⟩
  · intro i j hij _ _
    exact two_cycle hv (ne_of_lt hij)
  · intro a b hab _
    have hne : a ≠ b := ne_of_lt hab
    have h2 := two_cycle hv hne
    have hcard : ({a, b} : Finset (Fin p.n)).card = 2 := Finset.card_pair hne
    rw [hcard]
    simp only [Finset.sum_pair hne, Finset.sum_add_distrib]
    rw [sum_not_mem {a, b} (fun i => v.x i a), sum_not_mem {a, b} (fun i => v.x i b),
      sum_not_mem {a, b} (fun j => v.x a j), sum_not_mem {a, b} (fun j => v.x b j)]
    simp only [Finset.sum_pair hne, hv.hin, hv.hout, hv.hx_self, hne, Ne.symm hne, if_true,
      if_false, ne_eq, not_true_eq_false, not_false_eq_true]
    push_cast
    omega
