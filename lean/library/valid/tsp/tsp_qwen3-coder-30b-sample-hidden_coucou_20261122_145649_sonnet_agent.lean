/- LIBRARY LABELS
name:       tsp_qwen3-coder-30b-sample-hidden_coucou_20261122_145649_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_qwen3-coder-30b-sample-hidden_coucou_20261122_145649_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The cut I propose is a combinatorial subtour elimination constraint that prevents small cycles from forming in the solution. This is done by adding constraints that ensure any subset of nodes of size 2 or more cannot form a cycle unless they are part of a complete tour. Specifically, for each pair of nodes, I add a constraint that limits the sum of variables connecting them to at most 1, which pre...
families:   2-cycle elimination
labels:     2-cycle elimination; 2-cycle (subtour of length 2) elimination on non-depot city pairs; MTZ-derived pairwise arc exclusion
techniques: non-depot indices are distinct from the depot and from each other; MTZ constraint applied to arc (a,b) and to arc (b,a); case split on binary values of x a b and x b a; if both arcs are used, MTZ positions must strictly increase in both directions, a contradiction; adding the two MTZ inequalities cancels the position terms; linear arithmetic (omega) closes each binary case
summary:    The cut states that for any two distinct non-depot cities a and b, the arcs a->b and b->a cannot both be used, i.e. x_ab + x_ba <= 1. The proof instantiates the MTZ constraints for both arc directions, case splits on the binary values of the two arc variables, and in the case where both equal 1 the two MTZ inequalities sum to a contradiction, which omega discharges.
lines:      22 (proof part 11)
prover:     sonnet agent   source: tsp_qwen3-coder-30b-sample-hidden_coucou_20261122_145649_sonnet_agent   added: 2026-12-05
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Pairs of non-depot cities (indices 1 ≤ a < b) cannot be joined by arcs in both directions. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ a b : Fin p.n, 1 ≤ a.val → a.val < b.val → v.x a b + v.x b a ≤ 1

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf a b ha hab
  have hna : a ≠ depot p := fun h => by rw [h] at ha; exact absurd ha (by simp [depot])
  have hnb : b ≠ depot p := fun h => by rw [h] at hab; exact absurd hab (by simp [depot])
  have hne : a ≠ b := fun h => by rw [h] at hab; omega
  have h1 := hf.hmtz a b hna hnb hne
  have h2 := hf.hmtz b a hnb hna hne.symm
  rcases hf.hx_bin a b with h | h <;> rcases hf.hx_bin b a with h' | h' <;>
    simp only [h, h'] at h1 h2 ⊢ <;> omega

end EvoCut.Tsp.CutProof
