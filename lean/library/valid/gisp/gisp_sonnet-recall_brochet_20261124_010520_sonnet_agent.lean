/- LIBRARY LABELS
name:       gisp_sonnet-recall_brochet_20261124_010520_sonnet_agent
claim:      valid
problem:    gisp
python:     gisp_sonnet-recall_brochet_20261124_010520_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       These are wheel inequalities on the permanent-edge graph. Take a hub h and five of its permanent neighbours that contain a permanent 5-cycle (chords are allowed). Then 2·x[h] + sum of the rim x <= 2. If h is chosen, no rim node can be chosen, because they are all permanent neighbours of h, so the left side is 2. If h is not chosen, the rim contains a permanent 5-cycle, so at most 2 rim nodes can b...
families:   odd cycle or wheel
labels:     wheel inequality (5-cycle rim with hub); odd-hole / 5-cycle clique-type constraint on the permanent-edge conflict graph; odd wheel cut 2x[h] + sum rim x <= 2; stable set polytope odd-wheel inequality
techniques: every cycle produced by the DFS and hub enumeration is a 5-cycle whose consecutive nodes are permanently adjacent; every rim node is permanently adjacent to the hub; loop invariant over foldl: a property preserved by each step holds for the final result; path invariant for the DFS: path starts at s, is a chain of adjacent nodes, and all nodes are adjacent to the hub; deduplication and the global wheel cap only drop elements, so the property holds for the kept wheels; permanent edge constraint gives x_u + x_w <= 1 for adjacent nodes; x variables are binary, so the edge constraints on the 5 rim edges and 5 spokes give the bound by case analysis (omega); if x[h]=1 all rim nodes are 0; if x[h]=0 the rim sum is at most 2 since an odd cycle of 5 nodes has independence number 2
summary:    The cut says that for every hub h and 5-cycle rim found among its permanent neighbours, 2*x[h] + the sum of x over the rim is at most 2. The proof shows by foldl invariants through the DFS, hub search, deduplication and wheel list that every listed wheel has 5 consecutive adjacent rim nodes all adjacent to the hub, then combines the edge constraints x_u + x_w <= 1 with binarity of x and closes the arithmetic with omega.
lines:      240 (proof part 166)
prover:     sonnet agent   source: gisp_sonnet-recall_brochet_20261124_010520_sonnet_agent   added: 2026-12-02
lemmas:
  def padjP (p : Params) (a b : Fin p.n) : Prop
  def Cut (p : Params) (v : Vars p) : Prop
  def ChainP (p : Params) : List (Fin p.n) → Prop
  def PathInv (p : Params) (h s : Fin p.n) (path : List (Fin p.n)) : Prop
  def GoodW (p : Params) (h : Fin p.n) (c : List (Fin p.n)) : Prop
  lemma foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) (l : List α)
  lemma chain_snoc (p : Params) (v d : Fin p.n)
  lemma mem_sortedL (p : Params) (s : Finset (Fin p.n)) (v : Fin p.n)
  lemma mem_nbHub (p : Params) (h v w : Fin p.n) (hw : w ∈ nbHub p h v)
  lemma dfs_good (p : Params) (h s : Fin p.n) : ∀ (k : ℕ) (path : List (Fin p.n))
  lemma hubFound_good (p : Params) (h : Fin p.n) : ∀ c ∈ hubFound p h, GoodW p h c
  lemma dedup_good (p : Params) (h : Fin p.n) (l : List (List (Fin p.n)))
  lemma wheels_good (p : Params) : ∀ w ∈ wheelsP p, GoodW p w.1 w.2
  lemma adj_le (p : Params) (v : Vars p) (hf : Feasible p v) (u w : Fin p.n)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Gisp

open BigOperators Finset

namespace EvoCut.Gisp.CutProof

open Classical

/-- Permanent-edge adjacency of two nodes (Python `padj`). -/
def padjP (p : Params) (a b : Fin p.n) : Prop :=
  ∃ e : Fin p.nP, (p.pu e = a ∧ p.pv e = b) ∨ (p.pu e = b ∧ p.pv e = a)

/-- Permanent neighbours of a node, as a finset (Python `padj[h]`). -/
noncomputable def nbrsP (p : Params) (h : Fin p.n) : Finset (Fin p.n) :=
  Finset.univ.filter (fun v => padjP p h v)

/-- Python `nb[v] = padj[v] & N` for hub `h`. -/
noncomputable def nbHub (p : Params) (h v : Fin p.n) : Finset (Fin p.n) :=
  nbrsP p v ∩ nbrsP p h

/-- Elements of a finset in increasing order (Python `sorted`). -/
noncomputable def sortedL (p : Params) (s : Finset (Fin p.n)) : List (Fin p.n) :=
  (List.finRange p.n).filter (fun v => decide (v ∈ s))

/-- DFS state: the step counter and the list `found` of cycles. -/
structure DfsSt (p : Params) where
  steps : ℕ
  found : List (List (Fin p.n))

/-- The Python recursive `dfs()` (fuel-bounded; depth is at most 5), with the budget 3000 and per-hub cap 4. -/
noncomputable def dfsP (p : Params) (h s : Fin p.n) :
    ℕ → List (Fin p.n) → DfsSt p → DfsSt p
  | 0, _, st => st
  | k+1, path, st =>
    if 4 ≤ st.found.length ∨ 3000 < st.steps then st else
    ((sortedL p (nbHub p h (path.getLastD s))).foldl
      (fun (acc : DfsSt p × Bool) v =>
        if acc.2 then acc
        else if v ≤ s ∨ v ∈ path then acc
        else
          let st1 : DfsSt p := { acc.1 with steps := acc.1.steps + 1 }
          if 3000 < st1.steps ∨ 4 ≤ st1.found.length then (st1, true)
          else if path.length = 4 then
            (if s ∈ nbHub p h v then
              ({ st1 with found := st1.found ++ [path ++ [v]] }, false)
            else (st1, false))
          else (dfsP p h s k (path ++ [v]) st1, false))
      (st, false)).1

/-- The cycles found for hub `h` (loop over `s` in sorted `N`). -/
noncomputable def hubFound (p : Params) (h : Fin p.n) : List (List (Fin p.n)) :=
  ((sortedL p (nbrsP p h)).foldl
    (fun (st : DfsSt p) s =>
      if 4 ≤ st.found.length ∨ 3000 < st.steps then st
      else dfsP p h s 5 [s] st)
    ⟨0, []⟩).found

/-- Removes cycles with the same node set as an earlier one (the `seen` check). -/
noncomputable def dedupCyc (p : Params) (l : List (List (Fin p.n))) : List (List (Fin p.n)) :=
  l.foldl (fun acc c => if acc.any (fun d => decide (d.toFinset = c.toFinset)) then acc else acc ++ [c]) []

/-- The list `wheels` of (hub, cycle) pairs built by the Python code (global cap 600). -/
noncomputable def wheelsP (p : Params) : List (Fin p.n × List (Fin p.n)) :=
  (List.finRange p.n).foldl
    (fun acc h =>
      if 600 ≤ acc.length ∨ (nbrsP p h).card < 5 then acc
      else acc ++ (dedupCyc p (hubFound p h)).map (fun c => (h, c)))
    []

/-- The wheel cut: `2 x[h] + sum of x over the rim ≤ 2` for every wheel found. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ w ∈ wheelsP p, 2 * v.x w.1 + (w.2.map v.x).sum ≤ 2

private def ChainP (p : Params) : List (Fin p.n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => padjP p a b ∧ ChainP p (b :: t)

private def PathInv (p : Params) (h s : Fin p.n) (path : List (Fin p.n)) : Prop :=
  ∃ t, path = s :: t ∧ ChainP p path ∧ ∀ u ∈ path, padjP p h u

private def GoodW (p : Params) (h : Fin p.n) (c : List (Fin p.n)) : Prop :=
  ∃ a b c' d e, c = [a, b, c', d, e] ∧ padjP p a b ∧ padjP p b c' ∧ padjP p c' d ∧
    padjP p d e ∧ padjP p e a ∧ padjP p h a ∧ padjP p h b ∧ padjP p h c' ∧ padjP p h d ∧
    padjP p h e

private lemma foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) (l : List α) :
    ∀ b : β, P b → (∀ b, ∀ a ∈ l, P b → P (f b a)) → P (l.foldl f b) := by
  induction l with
  | nil => intro b hb _; simpa using hb
  | cons a l ih =>
    intro b hb hf
    exact ih _ (hf b a (by simp) hb) (fun b a' ha' => hf b a' (by simp [ha']))

private lemma chain_snoc (p : Params) (v d : Fin p.n) :
    ∀ l : List (Fin p.n), ChainP p l → padjP p (l.getLastD d) v → ChainP p (l ++ [v]) := by
  intro l
  induction l with
  | nil => intro _ _; simp [ChainP]
  | cons a l ih =>
    intro hc ha
    cases l with
    | nil => simp [ChainP, List.getLastD] at *; exact ha
    | cons b t =>
      simp only [ChainP] at hc
      have : (a :: b :: t).getLastD d = (b :: t).getLastD d := by simp [List.getLastD_cons]
      rw [this] at ha
      have := ih hc.2 ha
      simp only [List.cons_append, ChainP] at *
      exact ⟨hc.1, this⟩

private lemma mem_sortedL (p : Params) (s : Finset (Fin p.n)) (v : Fin p.n) :
    v ∈ sortedL p s → v ∈ s := by
  intro h
  unfold sortedL at h
  simpa using (List.mem_filter.mp h).2

private lemma mem_nbHub (p : Params) (h v w : Fin p.n) (hw : w ∈ nbHub p h v) :
    padjP p v w ∧ padjP p h w := by
  unfold nbHub nbrsP at hw
  simp at hw
  exact ⟨hw.1, hw.2⟩

private lemma dfs_good (p : Params) (h s : Fin p.n) : ∀ (k : ℕ) (path : List (Fin p.n))
    (st : DfsSt p), PathInv p h s path → (∀ c ∈ st.found, GoodW p h c) →
    ∀ c ∈ (dfsP p h s k path st).found, GoodW p h c := by
  intro k
  induction k with
  | zero => intro path st _ hst; simpa [dfsP] using hst
  | succ k ih =>
    intro path st hp hst
    rw [dfsP]
    by_cases hc : (4 ≤ st.found.length ∨ 3000 < st.steps)
    · rw [if_pos hc]; exact hst
    · rw [if_neg hc]
      obtain ⟨t, ht, hch, hall⟩ := hp
      refine foldl_inv (fun acc : DfsSt p × Bool => ∀ c ∈ acc.1.found, GoodW p h c) _ _ (st, false)
        hst ?_
      intro acc v hv hacc
      have hv' := mem_nbHub p h _ v (mem_sortedL p _ v hv)
      dsimp only at hacc ⊢
      split_ifs with h1 h2 h3 h4 h5
      · exact hacc
      · exact hacc
      · exact hacc
      · intro c hc'
        rcases List.mem_append.mp hc' with h6 | h6
        · exact hacc c h6
        · simp at h6
          subst h6
          have hlen : path.length = 4 := by assumption
          have hs : s ∈ nbHub p h v := by assumption
          have hs' := mem_nbHub p h v s hs
          subst ht
          match t, hlen with
          | [b, c, d], _ =>
            simp only [ChainP] at hch
            have hv'' : padjP p d v ∧ padjP p h v := by simpa [List.getLastD] using hv'
            replace hv' := hv''
            have h0 := hall s (by simp)
            have hb := hall b (by simp)
            have hc2 := hall c (by simp)
            have hd := hall d (by simp)
            exact ⟨s, b, c, d, v, rfl, hch.1, hch.2.1, hch.2.2.1, hv'.1, hs'.1, h0, hb, hc2, hd,
              hv'.2⟩
      · exact hacc
      · have hnv : path ++ [v] = s :: (t ++ [v]) := by rw [ht]; rfl
        refine ih (path ++ [v]) _ ⟨t ++ [v], hnv, chain_snoc p v s path hch hv'.1, ?_⟩ hacc
        intro u hu
        rcases List.mem_append.mp hu with h6 | h6
        · exact hall u h6
        · simp at h6; subst h6; exact hv'.2

private lemma hubFound_good (p : Params) (h : Fin p.n) : ∀ c ∈ hubFound p h, GoodW p h c := by
  unfold hubFound
  refine foldl_inv (fun st : DfsSt p => ∀ c ∈ st.found, GoodW p h c) _ _ ⟨0, []⟩ (by simp) ?_
  intro st s hs hst
  dsimp only at hst ⊢
  split_ifs with hc
  · exact hst
  · have hs' := mem_sortedL p _ s hs
    have hadj : padjP p h s := by simpa [nbrsP] using hs'
    exact dfs_good p h s 5 [s] st ⟨[], rfl, by simp [ChainP], by simpa using hadj⟩ hst

private lemma dedup_good (p : Params) (h : Fin p.n) (l : List (List (Fin p.n)))
    (hl : ∀ c ∈ l, GoodW p h c) : ∀ c ∈ dedupCyc p l, GoodW p h c := by
  unfold dedupCyc
  refine foldl_inv (fun acc : List (List (Fin p.n)) => ∀ c ∈ acc, GoodW p h c) _ _ [] (by simp) ?_
  intro acc c hc hacc
  dsimp only at hacc ⊢
  split_ifs with hd
  · exact hacc
  · intro d hd'
    rcases List.mem_append.mp hd' with h6 | h6
    · exact hacc d h6
    · simp at h6; subst h6; exact hl _ hc

private lemma wheels_good (p : Params) : ∀ w ∈ wheelsP p, GoodW p w.1 w.2 := by
  unfold wheelsP
  refine foldl_inv (fun acc : List (Fin p.n × List (Fin p.n)) => ∀ w ∈ acc, GoodW p w.1 w.2)
    _ _ [] (by simp) ?_
  intro acc h _ hacc
  dsimp only at hacc ⊢
  split_ifs with hd
  · exact hacc
  · intro w hw
    rcases List.mem_append.mp hw with h6 | h6
    · exact hacc w h6
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h6
      exact dedup_good p h _ (hubFound_good p h) c hc

private lemma adj_le (p : Params) (v : Vars p) (hf : Feasible p v) (u w : Fin p.n)
    (h : padjP p u w) : v.x u + v.x w ≤ 1 := by
  obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · have := hf.hperm e; rw [h1, h2] at this; exact this
  · have := hf.hperm e; rw [h1, h2] at this; linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf w hw
  obtain ⟨a, b, c, d, e, hc, h1, h2, h3, h4, h5, ha, hb, hc', hd, he⟩ := wheels_good p w hw
  rw [hc]
  have l1 := adj_le p v hf _ _ h1
  have l2 := adj_le p v hf _ _ h2
  have l3 := adj_le p v hf _ _ h3
  have l4 := adj_le p v hf _ _ h4
  have l5 := adj_le p v hf _ _ h5
  have m1 := adj_le p v hf _ _ ha
  have m2 := adj_le p v hf _ _ hb
  have m3 := adj_le p v hf _ _ hc'
  have m4 := adj_le p v hf _ _ hd
  have m5 := adj_le p v hf _ _ he
  have b1 := hf.hx_bin a
  have b2 := hf.hx_bin b
  have b3 := hf.hx_bin c
  have b4 := hf.hx_bin d
  have b5 := hf.hx_bin e
  have b0 := hf.hx_bin w.1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega
