/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b-sample_autruche_20261122_145651_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b-sample_autruche_20261122_145651_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The proposed cut is a combinatorial Benders-like constraint that prevents fractional sub-tours by ensuring that for any subset of cities, there must be at least one edge crossing from the subset to its complement. This is a standard valid inequality for TSP that strengthens the MTZ formulation without cutting off integer solutions. Unlike trivial bounds that are already satisfied at optimality, th...
families:   2-cycle elimination
labels:     2-cycle elimination; MTZ-based arc-pair exclusion on non-depot cities; anti-parallel arc packing x[i,j] + x[j,i] <= 1
techniques: case split on binary values of x[i,j] and x[j,i]; if at most one of the two arcs is used, the sum is at most 1 by direct substitution; MTZ constraint instantiated for both directions (i,j) and (j,i) between non-depot cities; when x[i,j] = 1 the MTZ position satisfies u_j >= u_i + 1; when x[j,i] = 1 the MTZ position satisfies u_i >= u_j + 1; adding the two MTZ inequalities gives 0 >= 2, a contradiction found by linarith; both arcs used simultaneously is infeasible, so the fourth case is closed by exfalso
summary:    For every pair of distinct non-depot cities i < j, the cut states that the two opposite arcs cannot both be used, i.e. x[i,j] + x[j,i] <= 1 (2-cycle elimination). The proof splits on the binary values of both variables; three cases follow by substitution, and in the case where both equal 1 the two MTZ constraints for (i,j) and (j,i) require each position to exceed the other, which linarith shows is contradictory.
lines:      26 (proof part 14)
prover:     sonnet agent   source: tsp_qwen3-coder-30b-sample_autruche_20261122_145651_sonnet_agent   added: 2026-12-05
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- For every pair of non-depot cities i < j, x[i,j] + x[j,i] ≤ 1. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i < j →
    v.x i j + v.x j i ≤ 1

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf i j hi hj hij
  have h1 := hf.hmtz i j hi hj (ne_of_lt hij)
  have h2 := hf.hmtz j i hj hi (ne_of_gt hij)
  rcases hf.hx_bin i j with h | h <;> rcases hf.hx_bin j i with h' | h'
  · rw [h, h']; norm_num
  · rw [h, h']; norm_num
  · rw [h, h']; norm_num
  · exfalso
    rw [h] at h1
    rw [h'] at h2
    linarith

end EvoCut.Tsp.CutProof
