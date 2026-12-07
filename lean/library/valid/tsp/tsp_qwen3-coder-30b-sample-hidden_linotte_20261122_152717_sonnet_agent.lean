/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b-sample-hidden_linotte_20261122_152717_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b-sample-hidden_linotte_20261122_152717_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The cut I propose is a lifted version of the subtour elimination constraint that leverages the structure of the MTZ formulation. Specifically, for any subset S of nodes that does not contain node 1, we can derive a valid inequality that prevents the formation of subtours entirely contained within S. This cut strengthens the formulation by eliminating fractional solutions that might otherwise be al...
families:   2-cycle elimination
labels:     2-cycle elimination; antiparallel arc pair bound x[a,b] + x[b,a] <= 1 on non-depot cities; MTZ-derived 2-cycle (subtour of length 2) cut
techniques: expand the double sum over the pair {a,b} into the two off-diagonal terms x[a,b] and x[b,a] (diagonal terms vanish since i = j); MTZ constraint for arc (a,b) with a,b non-depot gives a position inequality u_b >= u_a + 1 when x[a,b]=1; MTZ constraint for arc (b,a) gives u_a >= u_b + 1 when x[b,a]=1; if both arcs were used the two MTZ position inequalities would sum to a contradiction (0 >= 2); arc variables are binary, so case split on the four values of x[a,b], x[b,a]; close each case by linear arithmetic (omega) after substituting the binary values; a < b gives a ≠ b, so the pair sum has two distinct elements
summary:    The cut states that for every pair of distinct non-depot cities, the two opposite arcs x[a,b] and x[b,a] cannot both be used, i.e. their sum is at most 1 (2-cycle elimination). The proof expands the pair sums, takes the MTZ constraints for both arcs, splits on the binary values of the two variables, and in the case where both equal 1 the MTZ position inequalities contradict each other, with omega closing all cases.
lines:      23 (proof part 10)
prover:     sonnet agent   source: tsp_qwen3-coder-30b-sample-hidden_linotte_20261122_152717_sonnet_agent   added: 2026-12-05
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Every pair of non-depot cities a < b (Python cities 2..n, indices 1..n-1) satisfies x[a,b] + x[b,a] ≤ 1. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ a b : Fin p.n, a ≠ depot p → b ≠ depot p → a < b →
    ∑ i ∈ ({a, b} : Finset (Fin p.n)), ∑ j ∈ ({a, b} : Finset (Fin p.n)),
      (if i ≠ j then v.x i j else 0) ≤ ((2 : ℕ) : ℤ) - 1

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h a b ha hb hab
  have hne : a ≠ b := ne_of_lt hab
  have hba : b ≠ a := hne.symm
  rw [Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
  simp only [ne_eq, not_true_eq_false, if_false, hne, hba, not_false_eq_true, if_true]
  have h1 := h.hmtz a b ha hb hne
  have h2 := h.hmtz b a hb ha hba
  rcases h.hx_bin a b with e | e <;> rcases h.hx_bin b a with f | f <;>
    simp only [e, f] at h1 h2 ⊢ <;> push_cast <;> omega
