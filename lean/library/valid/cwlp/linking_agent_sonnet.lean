/- LIBRARY LABELS
name:       linking_agent_sonnet
claim:      valid
problem:    cwlp
python:     linking_agent_sonnet.py   (the cut's Python code and idea, next to this file)
idea:       a customer with a positive demand cannot be assigned to a closed warehouse, whose capacity row is 0
families:   strong linking
labels:     strong linking x <= y; variable upper bound (VUB) linking constraints; customer-to-open-facility assignment
techniques: case split on binary x[i,j] being 0 or 1; case split on binary y[j] being 0 or 1; if x <= 0 or y = 1 the inequality holds by integer arithmetic; when y[j] = 0 the capacity constraint has right-hand side 0; demands are strictly positive so each term d_k * x_kj is nonnegative; a single term of a nonnegative sum is at most the whole sum; x[i,j] = 1 and y[j] = 0 gives d_i <= 0, contradicting d_i > 0
summary:    The cut says customer i can be assigned to warehouse j only if j is open, i.e. x_ij <= y_j. The proof splits on the binary values of x_ij and y_j, and in the only bad case (x_ij = 1, y_j = 0) the capacity constraint forces the total assigned demand at j to be at most 0, while the sum is at least d_i > 0, a contradiction.
lines:      29 (proof part 18)
prover:     sonnet agent   source: linking_agent_sonnet   added: 2026-11-30
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Cwlp

open BigOperators Finset

namespace EvoCut.Cwlp.CutProof

/-- A customer is served only by an open warehouse. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ (i : Fin p.nI) (j : Fin p.nJ), v.x i j ≤ v.y j

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h i j
  rcases h.hx_bin i j with hx | hx
  · rcases h.hy_bin j with hy | hy <;> omega
  · rcases h.hy_bin j with hy | hy
    · exfalso
      have hc := h.hcap j
      rw [hy] at hc
      have hnn : ∀ k ∈ (Finset.univ : Finset (Fin p.nI)), 0 ≤ p.d k * (v.x k j : ℝ) := by
        intro k _
        rcases h.hx_bin k j with e | e <;> rw [e] <;> simp [(p.hd_pos k).le]
      have hle : p.d i * (v.x i j : ℝ) ≤ ∑ k : Fin p.nI, p.d k * (v.x k j : ℝ) :=
        Finset.single_le_sum hnn (Finset.mem_univ i)
      rw [hx] at hle
      have := p.hd_pos i
      simp at hc hle
      linarith
    · omega
