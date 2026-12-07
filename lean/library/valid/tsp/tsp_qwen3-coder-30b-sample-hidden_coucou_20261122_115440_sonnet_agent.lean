/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b-sample-hidden_coucou_20261122_115440_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b-sample-hidden_coucou_20261122_115440_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The cut I propose is a combinatorial cut that exploits the fact that in any valid tour, each node must be visited exactly once and the structure of the problem enforces certain relationships between variables. This cut is derived from the observation that for any subset S of nodes not containing the depot (node 1), the number of arcs entering S must be at least 1, which creates a valid inequality ...
families:   2-cycle elimination
labels:     2-cycle elimination; subtour elimination on node pairs (SEC of size 2); MTZ-implied valid inequality
techniques: binary variables sum to more than 1 forces both to equal 1; case split on binary values of x[i,j] and x[j,i] with omega; MTZ constraint for arc (i,j) active gives u_j >= u_i + 1; MTZ constraint for reverse arc (j,i) active gives u_i >= u_j + 1; two opposite MTZ position increases are contradictory; proof by contradiction on the negated cut
summary:    For every pair of distinct non-depot cities, the cut says the two opposite arcs x[i,j] and x[j,i] cannot both be used, which eliminates 2-cycles. The proof assumes the sum exceeds 1, deduces both binaries equal 1 by case analysis, instantiates the MTZ constraints for both arcs to get strictly increasing positions in both directions, and closes with a linear arithmetic contradiction.
lines:      27 (proof part 15)
prover:     sonnet agent   source: tsp_qwen3-coder-30b-sample-hidden_coucou_20261122_115440_sonnet_agent   added: 2026-12-05
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- For each pair of distinct non-depot cities i < j, x[i,j] + x[j,i] ≤ 1 (Python's `combinations(range(2, n+1), 2)`). -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ i j : Fin p.n, i ≠ depot p → j ≠ depot p → i < j →
    v.x i j + v.x j i ≤ 1

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h i j hi hj hij
  by_contra hcon
  have hne : i ≠ j := ne_of_lt hij
  have hxij : v.x i j = 1 := by
    rcases h.hx_bin i j with a | a <;> rcases h.hx_bin j i with b | b <;> omega
  have hxji : v.x j i = 1 := by
    rcases h.hx_bin i j with a | a <;> rcases h.hx_bin j i with b | b <;> omega
  have h1 := h.hmtz i j hi hj hne
  have h2 := h.hmtz j i hj hi hne.symm
  rw [hxij] at h1
  rw [hxji] at h2
  omega

end EvoCut.Tsp.CutProof
