/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b-sample-hidden_epervier_20261122_175858_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b-sample-hidden_epervier_20261122_175858_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The cut I propose is a strengthening of the MTZ constraints that prevents trivial subtours while being computationally efficient. Instead of adding all possible subset inequalities which would be exponential, I'll add a single valid inequality that cuts off fractional solutions where the sum of variables around any small subset exceeds the maximum allowed for a valid tour. This is a well-known lif...
families:   2-cycle elimination
labels:     2-cycle elimination; subtour elimination on node sets (size 2); MTZ-derived arc pair bound
techniques: binary x_ij + x_ji > 1 forces both to equal 1; case split on binary values of x[i,j] and x[j,i]; MTZ constraint with x=1 gives position increase u_j >= u_i + 1; applying MTZ in both directions yields contradictory position inequalities; sum of the two opposite MTZ inequalities gives 0 >= 2 (or n-based contradiction); proof by contradiction on the violated cut; distinct non-depot cities required for MTZ to apply
summary:    The cut states that for any two distinct non-depot cities i<j, the arcs i->j and j->i cannot both be used, i.e. x[i,j]+x[j,i] <= 1. The proof assumes the cut fails, uses binarity to force both arcs to 1, then instantiates the MTZ constraint in both directions so the position variables must strictly increase from i to j and from j to i, which omega finds contradictory.
lines:      26 (proof part 14)
prover:     sonnet agent   source: tsp_qwen3-coder-30b-sample-hidden_epervier_20261122_175858_sonnet_agent   added: 2026-12-05
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- For every pair of distinct non-depot cities i < j, x[i,j] + x[j,i] ≤ 1. -/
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
  have := p.hn
  omega
