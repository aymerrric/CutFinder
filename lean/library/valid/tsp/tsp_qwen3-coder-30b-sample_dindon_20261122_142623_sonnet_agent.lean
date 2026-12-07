/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b-sample_dindon_20261122_142623_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b-sample_dindon_20261122_142623_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The proposed cut is a valid subtour elimination constraint that prevents fractional solutions from forming partial tours. For any subset S of cities not containing the depot (city 1), if we sum all variables x[i,j] where i ∈ S and j ∉ S, this sum represents the number of edges leaving S. In a valid tour, this must be at least 1 since the tour must leave any subset of cities. However, my previous a...
families:   2-cycle elimination
labels:     2-cycle elimination; subtour elimination on node sets of size 2; MTZ-derived arc-pair inequality
techniques: MTZ constraint instantiated for arc (i,j) and reverse arc (j,i) between non-depot cities; x[i,j] and x[j,i] are binary so case split on four value combinations; if both arcs are used, MTZ gives u_i + 1 <= u_j and u_j + 1 <= u_i, which is contradictory; rewrite the binary values into the MTZ inequalities and close with linear arithmetic (omega); the remaining three cases satisfy the sum <= 1 directly by arithmetic; i < j gives i ≠ j so both MTZ hypotheses apply
summary:    The cut states that for any two distinct non-depot cities i < j, at most one of the arcs i->j and j->i is used, which rules out 2-cycles. The proof applies the MTZ constraint to both arcs, case splits on the binary values of x[i,j] and x[j,i], and in the case where both equal 1 the two MTZ inequalities give contradictory position orderings, which omega closes.
lines:      18 (proof part 6)
prover:     sonnet agent   source: tsp_qwen3-coder-30b-sample_dindon_20261122_142623_sonnet_agent   added: 2026-12-05
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- No 2-cycles: for all non-depot cities i < j, x[i,j] + x[j,i] ≤ 1. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i < j →
    v.x i j + v.x j i ≤ 1

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf i j hi hj hij
  have h1 := hf.hmtz i j hi hj (ne_of_lt hij)
  have h2 := hf.hmtz j i hj hi (ne_of_gt hij)
  rcases hf.hx_bin i j with a | a <;> rcases hf.hx_bin j i with b | b <;>
    first | omega | (exfalso; rw [a] at h1; rw [b] at h2; omega)
