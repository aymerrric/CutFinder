/- LIBRARY LABELS
name:       gisp_sonnet-sample_anchois_20261124_010520_sonnet_agent
claim:      valid
problem:    gisp
python:     gisp_sonnet-sample_anchois_20261124_010520_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Two chosen nodes joined by a permanent edge are forbidden, so the sum of x over any clique of the permanent graph is at most 1. Removal costs 1 against a weight of 100, so the optimum is close to a maximum independent set of the permanent graph, and the LP bound there is weak (x = 0.5 everywhere). For each permanent edge I greedily grow a maximal permanent clique, choosing the candidate with the m...
families:   clique of permanent edges
labels:     greedy maximal clique inequality on the permanent-edge graph; clique inequality sum x <= 1 (set packing / conflict graph clique); edge inequality x_i + x_j <= 1 lifted to cliques
techniques: greedy step preserves invariant: chosen vertices are pairwise adjacent; every remaining candidate is adjacent to all clique members; invariant holds for the initial edge endpoints and common-neighbour candidate set; invariant preserved by iterating the greedy step any number of times; adjacency in the permanent graph is symmetric; permanent edge constraint gives x_i + x_j <= 1 for adjacent nodes; induction on a pairwise-adjacent finset: binary x at 1 forces all other members to 0; sum of binaries over a pairwise-conflicting set is at most 1
summary:    For each permanent edge, the greedily grown maximal clique of the permanent graph (when it has at least 3 nodes) satisfies sum of x over the clique <= 1. The proof shows by induction that the greedy procedure maintains a pairwise-adjacent clique with all candidates adjacent to it, then shows by induction on the finset that pairwise edge constraints x_i + x_j <= 1 with binary x give a clique sum of at most 1.
lines:      123 (proof part 87)
prover:     sonnet agent   source: gisp_sonnet-sample_anchois_20261124_010520_sonnet_agent   added: 2026-12-02
lemmas:
  def padj (p : Params) (i j : Fin p.n) : Prop
  def Cut (p : Params) (v : Vars p) : Prop
  lemma padj_symm (p : Params) {i j : Fin p.n} (h : padj p i j) : padj p j i
  lemma adj_le (p : Params) (v : Vars p) (hf : Feasible p v) {i j : Fin p.n}
  def Inv (p : Params) (s : Finset (Fin p.n) × Finset (Fin p.n)) : Prop
  lemma gstep_inv (p : Params) (s : Finset (Fin p.n) × Finset (Fin p.n)) (h : Inv p s)
  lemma iter_inv (p : Params) (k : ℕ) (s : Finset (Fin p.n) × Finset (Fin p.n)) (h : Inv p s)
  lemma sum_le (p : Params) (v : Vars p) (hf : Feasible p v) (S : Finset (Fin p.n))
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Gisp

open BigOperators Finset

namespace EvoCut.Gisp.CutProof

open Classical in
/-- Adjacency in the permanent graph. -/
def padj (p : Params) (i j : Fin p.n) : Prop :=
  ∃ e : Fin p.nP, (p.pu e = i ∧ p.pv e = j) ∨ (p.pu e = j ∧ p.pv e = i)

open Classical in
/-- Number of candidates in `cand` adjacent to `w`, i.e. `len(_cand & _adj[w])`. -/
noncomputable def pcnt (p : Params) (cand : Finset (Fin p.n)) (w : Fin p.n) : ℕ :=
  (cand.filter (fun u => padj p w u)).card

open Classical in
/-- One greedy step: pick the candidate maximizing (count, -w), add it to the clique, and intersect the candidates with its neighbours. -/
noncomputable def gstep (p : Params) (s : Finset (Fin p.n) × Finset (Fin p.n)) :
    Finset (Fin p.n) × Finset (Fin p.n) :=
  if h : ∃ v ∈ s.2, ∀ w ∈ s.2, w ≠ v →
      (pcnt p s.2 w < pcnt p s.2 v ∨ (pcnt p s.2 w = pcnt p s.2 v ∧ v < w)) then
    (insert h.choose s.1, s.2.filter (fun u => padj p h.choose u))
  else s

open Classical in
/-- The greedy maximal permanent clique grown from permanent edge `e` (n steps suffice, extra steps do nothing). -/
noncomputable def gclique (p : Params) (e : Fin p.nP) : Finset (Fin p.n) :=
  ((gstep p)^[p.n] ({p.pu e, p.pv e},
    Finset.univ.filter (fun u => padj p (p.pu e) u ∧ padj p (p.pv e) u))).1

/-- For every permanent edge, its greedy clique, if of size at least 3, has sum of x at most 1. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ e : Fin p.nP, 3 ≤ (gclique p e).card → ∑ k ∈ gclique p e, v.x k ≤ 1

private lemma padj_symm (p : Params) {i j : Fin p.n} (h : padj p i j) : padj p j i := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.symm⟩

private lemma adj_le (p : Params) (v : Vars p) (hf : Feasible p v) {i j : Fin p.n}
    (h : padj p i j) : v.x i + v.x j ≤ 1 := by
  obtain ⟨e, he⟩ := h
  have := hf.hperm e
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at this; exact this
  · rw [h1, h2] at this; linarith

private def Inv (p : Params) (s : Finset (Fin p.n) × Finset (Fin p.n)) : Prop :=
  (∀ a ∈ s.1, ∀ b ∈ s.1, a ≠ b → padj p a b) ∧ (∀ c ∈ s.2, ∀ a ∈ s.1, padj p a c)

open Classical in
private lemma gstep_inv (p : Params) (s : Finset (Fin p.n) × Finset (Fin p.n)) (h : Inv p s) :
    Inv p (gstep p s) := by
  unfold gstep
  split_ifs with hx
  · have hv := hx.choose_spec.1
    set v := hx.choose
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact padj_symm p (h2 v hv b hb)
      · exact h2 v hv a ha
      · exact h1 a ha b hb hab
    · intro c hc a ha
      simp only [Finset.mem_filter] at hc
      simp only [Finset.mem_insert] at ha
      rcases ha with rfl | ha
      · exact hc.2
      · exact h2 c hc.1 a ha
  · exact h

open Classical in
private lemma iter_inv (p : Params) (k : ℕ) (s : Finset (Fin p.n) × Finset (Fin p.n)) (h : Inv p s) :
    Inv p ((gstep p)^[k] s) := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ]; exact ih _ (gstep_inv p s h)

private lemma sum_le (p : Params) (v : Vars p) (hf : Feasible p v) (S : Finset (Fin p.n))
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → padj p a b) : ∑ k ∈ S, v.x k ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ih' := ih (fun x hx y hy hxy => hS x (Finset.mem_insert_of_mem hx) y
      (Finset.mem_insert_of_mem hy) hxy)
    rw [Finset.sum_insert ha]
    rcases hf.hx_bin a with h0 | h1
    · rw [h0]; linarith
    · have : ∑ k ∈ S, v.x k ≤ 0 := by
        apply Finset.sum_nonpos
        intro b hb
        have hab : a ≠ b := fun e => ha (e ▸ hb)
        have := adj_le p v hf (hS a (Finset.mem_insert_self _ _) b
          (Finset.mem_insert_of_mem hb) hab)
        rcases hf.hx_bin b with h | h <;> omega
      rw [h1]; linarith

open Classical in
theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf e _
  have hinv : Inv p ({p.pu e, p.pv e},
      Finset.univ.filter (fun u => padj p (p.pu e) u ∧ padj p (p.pv e) u)) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      have h1 : padj p (p.pu e) (p.pv e) := ⟨e, Or.inl ⟨rfl, rfl⟩⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact h1
      · exact padj_symm p h1
      · exact absurd rfl hab
    · intro c hc a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hc.1
      · exact hc.2
  have := iter_inv p p.n _ hinv
  exact sum_le p v hf _ this.1
