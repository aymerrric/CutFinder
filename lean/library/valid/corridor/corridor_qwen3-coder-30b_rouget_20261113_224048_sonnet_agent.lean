/- LIBRARY LABELS
name:       corridor_qwen3-coder-30b_rouget_20261113_224048_sonnet_agent
claim:      valid
problem:    corridor
python:     corridor_qwen3-coder-30b_rouget_20261113_224048_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       I will create a valid cut that leverages the fundamental relationship between the budget constraint and the connectivity requirement. Since every reserve must be included in the solution (x[t] = 1 for all reserves t), and the total cost cannot exceed the budget, any valid solution must satisfy that the sum of costs of selected cells is at most the budget. This constraint is trivially valid because...
families:   flow linking; budget bound or fixing
labels:     flow-on-bought-cells linking f[i,j] <= n·x[i]; big-M variable upper bound on arc flow; flow conservation (balance) constraints; budget knapsack constraint
techniques: budget and balance constraints carry over directly from the hypotheses; case split on the binary x at the tail of the arc; if x[tail]=0 then the tail is not the root, since the root cell is reserved/bought; if x[tail]=0 then every incoming arc has zero flow by the arc linking x constraint on the head, so inflow is 0; balance at an unbought non-root node gives 0 = 0 + outflow, so outflow is 0; a single nonnegative arc flow is bounded by the sum of nonnegative outflows (single_le_sum); if x[tail]=1 then f[a] <= x[head]*bound from the arc constraint, with x[head] binary case split, gives f[a] <= n
summary:    The cut restates the budget and balance constraints and adds the strong linking f[a] <= n·x[tail a], so flow leaves only cells that are bought. The proof copies the first and third parts from the hypotheses, then splits on the binary x at the arc's tail: if it is 0, the node is not the root and has no inflow, so balance forces total outflow to 0 and hence f[a] = 0 by nonnegativity; if it is 1, the existing arc bound (with a case split on x at the head) gives f[a] <= n.
lines:      52 (proof part 37)
prover:     sonnet agent   source: corridor_qwen3-coder-30b_rouget_20261113_224048_sonnet_agent   added: 2026-12-01
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Corridor

open BigOperators Finset

namespace EvoCut.Corridor.CutProof

/-- The cut: the budget constraint again, flow only out of bought cells (`f[i,j] ≤ n·x[i]`), and the balance constraints again. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∑ i : Fin p.n, p.cost i * (v.x i : ℝ) ≤ p.budget) ∧
  (∀ a : Arc p, v.f a ≤ (p.n : ℝ) * (v.x (tail p a) : ℝ)) ∧
  (∀ j : Fin p.n,
    (∑ a ∈ univ.filter (fun a : Arc p => head p a = j), v.f a) + (if j = root p then v.y else 0) =
      (v.x j : ℝ) + ∑ a ∈ univ.filter (fun a : Arc p => tail p a = j), v.f a)

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  refine ⟨h.hbudget, ?_, h.hbalance⟩
  intro a
  have hn : (0:ℝ) ≤ (p.n : ℝ) := Nat.cast_nonneg _
  rcases h.hx_bin (tail p a) with h0 | h1
  · have hroot : tail p a ≠ root p := by
      intro he
      have := h.hreserve ⟨0, p.hnR⟩
      unfold root at he
      rw [he] at h0
      omega
    have hin : ∑ b ∈ univ.filter (fun b : Arc p => head p b = tail p a), v.f b = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      have hb' := (Finset.mem_filter.mp hb).2
      have h1 := h.harc b
      rw [hb', h0] at h1
      have := h.hf_nn b
      simp at h1
      linarith
    have hbal := h.hbalance (tail p a)
    rw [if_neg hroot, hin, h0] at hbal
    have hle : v.f a ≤ ∑ b ∈ univ.filter (fun b : Arc p => tail p b = tail p a), v.f b :=
      Finset.single_le_sum (f := v.f) (fun b _ => h.hf_nn b) (by simp)
    rw [h0]
    simp at hbal ⊢
    linarith
  · have h1' := h.harc a
    rcases h.hx_bin (head p a) with k0 | k1
    · rw [k0] at h1'
      rw [h1]
      simp at h1' ⊢
      linarith
    · rw [k1] at h1'
      rw [h1]
      simpa using h1'
