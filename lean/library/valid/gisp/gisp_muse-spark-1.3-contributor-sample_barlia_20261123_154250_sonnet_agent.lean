/- LIBRARY LABELS
name:       gisp_muse-spark-1.3-contributor-sample_barlia_20261123_154250_sonnet_agent
claim:      valid
problem:    gisp
python:     gisp_muse-spark-1.3-contributor-sample_barlia_20261123_154250_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       For any set S that is a clique in the union of permanent and removable edges, any feasible integer support T in S must be permanent-independent and therefore pairwise removable, so at least |T|(|T|-1)/2 removable y's are forced to 1; hence w*sum_S x - c*sum_{R(S)} y <= max_{k<=a} w*k-c*k(k-1)/2 where a is the permanent independence number of S, which holds for every feasible integer point and neve...
families:   clique with removable edges
labels:     clique cut on greedy maximal cliques of the union graph; clique-based edge-removal profit bound (weight*k - cost*C(k,2)); permanent-independence-number bound alpha on selected nodes
techniques: greedy step maintains invariant: chosen nodes pairwise adjacent and adjacent to all remaining candidates; iterating the greedy step preserves the clique invariant so the output is a clique in the union graph; binary x: sum over clique equals the number of selected nodes T; selected nodes contain no permanent edge, so |T| <= permanent independence number of the clique; adjacent selected pair with no permanent edge must be joined by a removable edge (ordered ru < rv); removable edge with both endpoints selected is forced to y=1, so at least C(|T|,2) such y's are 1; counting unordered pairs: 2*|{i<j}| = k(k-1) via offDiag split by symmetry; bound weight*k - cost*C(k,2) by the max over k <= alpha, using nonnegative cost
summary:    The cut states that for any greedily grown clique C of the union (permanent plus removable) graph, weight times the number of selected nodes in C minus cost times the number of removed edges inside C is at most alpha, the maximum of weight*k - cost*C(k,2) over k up to the permanent independence number of C. The proof shows the greedy output is a clique by an invariant, then for the selected set T of size k shows T is permanently independent (so k <= alpha's range) and every pair in T is a removable edge with y=1, giving at least C(k,2) removed edges, and concludes with nonnegative cost and the
lines:      229 (proof part 177)
prover:     sonnet agent   source: gisp_muse-spark-1.3-contributor-sample_barlia_20261123_154250_sonnet_agent   added: 2026-12-01
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma adj_symm (p : Params) (u w : Fin p.n) : w ∈ adjSet p u → u ∈ adjSet p w
  def Inv (p : Params) (st : Finset (Fin p.n) × Finset (Fin p.n)) : Prop
  lemma step_aux (p : Params) (st : Finset (Fin p.n) × Finset (Fin p.n))
  lemma step_inv (p : Params) (st : Finset (Fin p.n) × Finset (Fin p.n))
  lemma iter_inv (p : Params) (k : ℕ) (st : Finset (Fin p.n) × Finset (Fin p.n))
  lemma clique_prop (p : Params) (s : Fin p.n)
  lemma card_pairs {n : ℕ} (T : Finset (Fin n))
  lemma main (p : Params) (v : Vars p) (hf : Feasible p v) (C : Finset (Fin p.n))
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Gisp

open BigOperators Finset

namespace EvoCut.Gisp.CutProof

open Classical

/-- Neighbours of node `u` in the union of permanent and removable edges. -/
noncomputable def adjSet (p : Params) (u : Fin p.n) : Finset (Fin p.n) :=
  Finset.univ.filter fun w =>
    (∃ e : Fin p.nP, (p.pu e = u ∧ p.pv e = w) ∨ (p.pu e = w ∧ p.pv e = u)) ∨
    (∃ e : Fin p.nR, (p.ru e = u ∧ p.rv e = w) ∨ (p.ru e = w ∧ p.rv e = u))

/-- One greedy step: add the candidate with most neighbours in `cand` (ties go to the smallest index), then restrict `cand` to its neighbours. -/
noncomputable def greedyStep (p : Params)
    (st : Finset (Fin p.n) × Finset (Fin p.n)) : Finset (Fin p.n) × Finset (Fin p.n) :=
  if h : (st.2.filter (fun u => ∀ w ∈ st.2,
      ((adjSet p w) ∩ st.2).card ≤ ((adjSet p u) ∩ st.2).card)).Nonempty then
    (insert ((st.2.filter (fun u => ∀ w ∈ st.2,
        ((adjSet p w) ∩ st.2).card ≤ ((adjSet p u) ∩ st.2).card)).min' h) st.1,
     st.2 ∩ adjSet p ((st.2.filter (fun u => ∀ w ∈ st.2,
        ((adjSet p w) ∩ st.2).card ≤ ((adjSet p u) ∩ st.2).card)).min' h))
  else st

/-- The maximal clique of the union graph grown greedily from node `s`, as a set. -/
noncomputable def greedyClique (p : Params) (s : Fin p.n) : Finset (Fin p.n) :=
  ((greedyStep p)^[p.n + 1] ({s}, adjSet p s)).1

/-- Permanent independence number of the node set `C`. -/
noncomputable def permIndep (p : Params) (C : Finset (Fin p.n)) : ℕ :=
  (C.powerset.filter (fun T => ∀ i ∈ T, ∀ j ∈ T,
      ¬ ∃ e : Fin p.nP, p.pu e = i ∧ p.pv e = j)).sup Finset.card

/-- The bound alpha: the maximum over k ≤ a of weight*k - cost*(k(k-1)/2). -/
noncomputable def alphaBound (p : Params) (a : ℕ) : ℝ :=
  (Finset.range (a + 1)).sup' Finset.nonempty_range_succ
    (fun k => p.weight * (k : ℝ) - p.cost * (((k * (k - 1) / 2 : ℕ)) : ℝ))

/-- The clique cut, for the greedy clique grown from every node `s`. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ s : Fin p.n,
    3 ≤ (greedyClique p s).card →
    p.weight * ((greedyClique p s).card : ℝ) > 2 * alphaBound p (permIndep p (greedyClique p s)) →
    (∃ e : Fin p.nR, p.ru e ∈ greedyClique p s ∧ p.rv e ∈ greedyClique p s) →
    p.weight * ∑ i ∈ greedyClique p s, (v.x i : ℝ)
      - p.cost * ∑ e ∈ Finset.univ.filter
          (fun e : Fin p.nR => p.ru e ∈ greedyClique p s ∧ p.rv e ∈ greedyClique p s),
          (v.y e : ℝ)
      ≤ alphaBound p (permIndep p (greedyClique p s))

private lemma adj_symm (p : Params) (u w : Fin p.n) : w ∈ adjSet p u → u ∈ adjSet p w := by
  intro h
  simp only [adjSet, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  rcases h with ⟨e, he⟩ | ⟨e, he⟩
  · exact Or.inl ⟨e, he.symm⟩
  · exact Or.inr ⟨e, he.symm⟩

private def Inv (p : Params) (st : Finset (Fin p.n) × Finset (Fin p.n)) : Prop :=
  (∀ a ∈ st.1, ∀ b ∈ st.1, a ≠ b → b ∈ adjSet p a) ∧ (∀ a ∈ st.1, ∀ b ∈ st.2, b ∈ adjSet p a)

private lemma step_aux (p : Params) (st : Finset (Fin p.n) × Finset (Fin p.n))
    (m : Fin p.n) (hm : m ∈ st.2) (h : Inv p st) :
    Inv p (insert m st.1, st.2 ∩ adjSet p m) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact adj_symm p _ _ (h2 b hb a hm)
    · exact h2 a ha b hm
    · exact h1 a ha b hb hab
  · intro a ha b hb
    simp only [Finset.mem_insert] at ha
    simp only [Finset.mem_inter] at hb
    rcases ha with rfl | ha
    · exact hb.2
    · exact h2 a ha b hb.1

private lemma step_inv (p : Params) (st : Finset (Fin p.n) × Finset (Fin p.n))
    (h : Inv p st) : Inv p (greedyStep p st) := by
  unfold greedyStep
  split_ifs with hne
  · exact step_aux p st _ (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1 h
  · exact h

private lemma iter_inv (p : Params) (k : ℕ) (st : Finset (Fin p.n) × Finset (Fin p.n))
    (h : Inv p st) : Inv p ((greedyStep p)^[k] st) := by
  induction k generalizing st with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ]; exact ih _ (step_inv p _ h)

private lemma clique_prop (p : Params) (s : Fin p.n) :
    ∀ a ∈ greedyClique p s, ∀ b ∈ greedyClique p s, a ≠ b → b ∈ adjSet p a := by
  have := iter_inv p (p.n + 1) ({s}, adjSet p s) (by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp at ha hb; exact absurd (hb.trans ha.symm) hab.symm
    · intro a ha b hb
      simp at ha; subst ha; exact hb)
  exact this.1

private lemma card_pairs {n : ℕ} (T : Finset (Fin n)) :
    2 * ((T ×ˢ T).filter (fun q : Fin n × Fin n => q.1 < q.2)).card
      = T.card * (T.card - 1) := by
  have h1 : ((T ×ˢ T).filter (fun q : Fin n × Fin n => q.1 < q.2)).card
      = ((T ×ˢ T).filter (fun q : Fin n × Fin n => q.2 < q.1)).card := by
    apply Finset.card_nbij' Prod.swap Prod.swap <;> intro q hq <;>
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_coe, Prod.fst_swap,
        Prod.snd_swap, Prod.swap_swap] at hq ⊢ <;> tauto
  have hs : (T ×ˢ T).card = T.card * T.card := by simp
  have hd : T.offDiag.card = T.card * T.card - T.card := Finset.offDiag_card T
  have hle : T.card ≤ T.card * T.card := Nat.le_mul_self _
  have hoff : T.offDiag.card = ((T ×ˢ T).filter (fun q : Fin n × Fin n => q.1 < q.2)).card
      + ((T ×ˢ T).filter (fun q : Fin n × Fin n => q.2 < q.1)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext q
      simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases lt_or_gt_of_ne h3 with h | h
        · exact Or.inl ⟨⟨h1, h2⟩, h⟩
        · exact Or.inr ⟨⟨h1, h2⟩, h⟩
      · rintro (⟨⟨h1, h2⟩, h⟩ | ⟨⟨h1, h2⟩, h⟩)
        · exact ⟨h1, h2, h.ne⟩
        · exact ⟨h1, h2, h.ne'⟩
    · rw [Finset.disjoint_left]
      intro q hq hq'
      simp only [Finset.mem_filter] at hq hq'
      exact absurd hq.2 (not_lt.mpr hq'.2.le)
  rw [Nat.mul_sub, mul_one]
  omega

private lemma main (p : Params) (v : Vars p) (hf : Feasible p v) (C : Finset (Fin p.n))
    (hC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → b ∈ adjSet p a) :
    p.weight * ∑ i ∈ C, (v.x i : ℝ)
      - p.cost * ∑ e ∈ Finset.univ.filter
          (fun e : Fin p.nR => p.ru e ∈ C ∧ p.rv e ∈ C), (v.y e : ℝ)
      ≤ alphaBound p (permIndep p C) := by
  set T := C.filter (fun i => v.x i = 1) with hT
  have hsum : ∑ i ∈ C, (v.x i : ℝ) = (T.card : ℝ) := by
    rw [hT, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rcases hf.hx_bin i with h | h <;> simp [h]
  have hTind : T.card ≤ permIndep p C := by
    unfold permIndep
    apply Finset.le_sup (f := Finset.card)
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro i hi j hj ⟨e, h1, h2⟩
    have := hf.hperm e
    rw [hT, Finset.mem_filter] at hi hj
    rw [h1, h2] at this
    omega
  have hedge : ∀ i ∈ T, ∀ j ∈ T, i < j → ∃ e : Fin p.nR, p.ru e = i ∧ p.rv e = j := by
    intro i hi j hj hij
    have hi' := hi
    have hj' := hj
    rw [hT, Finset.mem_filter] at hi' hj'
    have hadj := hC i hi'.1 j hj'.1 hij.ne
    simp only [adjSet, Finset.mem_filter, Finset.mem_univ, true_and] at hadj
    rcases hadj with ⟨e, he⟩ | ⟨e, he⟩
    · exfalso
      have := hf.hperm e
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at this <;> omega
    · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨e, h1, h2⟩
      · exfalso
        have := p.hR_lt e
        rw [h1, h2] at this
        exact absurd (hij.trans this) (lt_irrefl _)
  set E' := Finset.univ.filter (fun e : Fin p.nR => p.ru e ∈ T ∧ p.rv e ∈ T) with hE'
  set P := (T ×ˢ T).filter (fun q : Fin p.n × Fin p.n => q.1 < q.2) with hP
  have hPcard : P.card ≤ E'.card := by
    calc P.card ≤ (E'.image (fun e => (p.ru e, p.rv e))).card := by
          apply Finset.card_le_card
          intro q hq
          rw [hP, Finset.mem_filter, Finset.mem_product] at hq
          obtain ⟨e, h1, h2⟩ := hedge q.1 hq.1.1 q.2 hq.1.2 hq.2
          rw [Finset.mem_image]
          refine ⟨e, ?_, by ext <;> simp [h1, h2]⟩
          rw [hE', Finset.mem_filter]
          exact ⟨Finset.mem_univ _, h1 ▸ hq.1.1, h2 ▸ hq.1.2⟩
      _ ≤ E'.card := Finset.card_image_le
  have hyE : ∀ e ∈ E', v.y e = 1 := by
    intro e he
    rw [hE', Finset.mem_filter] at he
    have h1 := (Finset.mem_filter.mp he.2.1).2
    have h2 := (Finset.mem_filter.mp he.2.2).2
    have := hf.hrem e
    rcases hf.hy_bin e with h | h <;> omega
  have hsub : E' ⊆ Finset.univ.filter (fun e : Fin p.nR => p.ru e ∈ C ∧ p.rv e ∈ C) := by
    intro e he
    rw [hE', Finset.mem_filter] at he
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp he.2.1).1, (Finset.mem_filter.mp he.2.2).1⟩
  have hysum : (E'.card : ℝ) ≤ ∑ e ∈ Finset.univ.filter
      (fun e : Fin p.nR => p.ru e ∈ C ∧ p.rv e ∈ C), (v.y e : ℝ) := by
    have h1 : ∑ e ∈ E', (v.y e : ℝ) = E'.card := by
      rw [Finset.sum_congr rfl (fun e he => by rw [hyE e he])]
      simp
    rw [← h1]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro e _ _
    rcases hf.hy_bin e with h | h <;> simp [h]
  have hk : (T.card * (T.card - 1) / 2 : ℕ) ≤ E'.card := by
    have h2 : 2 * P.card = T.card * (T.card - 1) := card_pairs T
    have : T.card * (T.card - 1) / 2 = P.card := by omega
    omega
  have hkR : (((T.card * (T.card - 1) / 2 : ℕ)) : ℝ) ≤ E'.card := by exact_mod_cast hk
  have hα : p.weight * (T.card : ℝ) - p.cost * (((T.card * (T.card - 1) / 2 : ℕ)) : ℝ)
      ≤ alphaBound p (permIndep p C) := by
    unfold alphaBound
    exact Finset.le_sup' (fun k : ℕ => p.weight * (k : ℝ) - p.cost * (((k * (k - 1) / 2 : ℕ)) : ℝ))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hTind))
  rw [hsum]
  have := p.hcost_nn
  nlinarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf s _ _ _
  exact main p v hf _ (clique_prop p s)

end EvoCut.Gisp.CutProof
