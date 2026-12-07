/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b-recall_autruche_20261122_200018_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b-recall_autruche_20261122_200018_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The issue is with variable references - I need to use the model's stored variables. The most effective cut that's widely known and used for MTZ formulations is the **cycle elimination constraint** which prevents the formation of any subtour of size less than n. This is achieved by adding constraints that ensure if a subset of cities forms a cycle, it must include the depot city 1, thus forcing the...
families:   2-cycle elimination
labels:     2-cycle elimination; subtour elimination on node pairs (non-depot); MTZ-derived pairwise arc exclusion
techniques: MTZ constraint for arc (a,b) between non-depot cities forces position u_b >= u_a + 1 when x[a,b]=1; applying the MTZ constraint to both arc directions (a,b) and (b,a); case split on the binary values of x[a,b] and x[b,a]; both arcs equal to 1 gives contradictory MTZ position inequalities; reduce each case to linear integer arithmetic closed by omega; a < b implies a ≠ b so both MTZ instances apply
summary:    The cut states that for any two distinct non-depot cities a < b, the arcs a->b and b->a cannot both be used, i.e. x[a,b] + x[b,a] <= 1. The proof instantiates the MTZ constraints for both directions, case-splits on the binary values of the two variables, and in the case where both equal 1 the two MTZ inequalities contradict each other, which omega closes.
lines:      19 (proof part 7)
prover:     sonnet agent   source: tsp_qwen3-coder-30b-recall_autruche_20261122_200018_sonnet_agent   added: 2026-12-05
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Python's `combinations(range(2, n+1), 2)` gives pairs a < b of non-depot cities. For each pair, x[a,b] + x[b,a] <= len(S) - 1 = 1. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ a b : Fin p.n, a ≠ depot p → b ≠ depot p → a < b →
    v.x a b + v.x b a ≤ 1

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf a b ha hb hab
  have hne : a ≠ b := ne_of_lt hab
  have h1 := hf.hmtz a b ha hb hne
  have h2 := hf.hmtz b a hb ha hne.symm
  rcases hf.hx_bin a b with h | h <;> rcases hf.hx_bin b a with h' | h' <;>
    simp only [h, h'] at h1 h2 ⊢ <;> omega
