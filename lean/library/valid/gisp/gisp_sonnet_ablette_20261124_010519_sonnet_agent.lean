/- LIBRARY LABELS
name:       gisp_sonnet_ablette_20261124_010519_sonnet_agent
claim:      valid
problem:    gisp
python:     gisp_sonnet_ablette_20261124_010519_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This keeps the y-lifted edge-star rows, capped at n and ranked by gain. For a permanent edge (i,j) with common permanent neighbours C, partitioned into cliques of the permanent-plus-removable graph, the row is Σ_C x − Σ_{removable pairs inside the cliques} y + θ(x_i+x_j) ≤ θ. If x_i or x_j is 1, every node in C is 0. Otherwise each clique contributes at most 1, because t chosen nodes need C(t,2) r...
families:   clique with removable edges; star or matching around a hub; clique of permanent edges
labels:     clique inequality with removable-edge correction; edge-star inequality on common neighbours of a permanent edge; clique partition star cuts; greedy clique partition of common neighbourhood; partition-clique rows on large greedy cliques
techniques: a clique of pairwise adjacent nodes has at most one selected node unless removable edges are paid for by y; selected nodes T in a clique: each pair needs a removable edge with y=1, so |T|(|T|-1) <= 2*|E_T|; (t-1)(t-2) >= 0 gives t - E_T <= 1 for integer t; permanent edge constraint x_u + x_v <= 1 forces common neighbours to zero when an endpoint is selected; case split on whether an endpoint of the permanent edge is selected; sum over disjoint cliques of per-clique bounds, with removed-edge indicator dominating the sum of per-clique indicators; greedy insertion into cliques (addTo) preserves clique property and nodup via list permutation invariants; greedy clique growth and extension keep nodes pairwise adjacent and distinct (induction with fuel)
summary:    The cut consists of edge-star rows, which bound the common neighbours of a permanent edge partitioned into greedy cliques, and partition-clique rows saying sum of x over a clique minus removed edges inside it is at most 1. The proof shows each clique row by counting selected nodes and removable edges with a quadratic bound, sums over disjoint cliques, handles the star row by case analysis on the edge endpoints, and proves the greedy constructions produce nodup pairwise-adjacent cliques.
lines:      502 (proof part 380)
prover:     sonnet agent   source: gisp_sonnet_ablette_20261124_010519_sonnet_agent   added: 2026-12-02
lemmas:
  def adjP (p : Params) (a b : Fin p.n) : Prop
  def adjR (p : Params) (a b : Fin p.n) : Prop
  def adjA (p : Params) (a b : Fin p.n) : Prop := adjP p a b ∨ adjR p a
  def starRow (p : Params) (s : Vars p) (e : Fin p.nP) : Prop
  def Cut (p : Params) (v : Vars p) : Prop
  lemma adjP_symm (p : Params) {a b : Fin p.n} (h : adjP p a b) : adjP p b a
  lemma adjR_symm (p : Params) {a b : Fin p.n} (h : adjR p a b) : adjR p b a
  lemma adjA_symm (p : Params) {a b : Fin p.n} (h : adjA p a b) : adjA p b a
  lemma adjA_irrefl (p : Params) (a : Fin p.n) : ¬ adjA p a a
  lemma adjP_le (p : Params) {v : Vars p} (hf : Feasible p v) {a b : Fin p.n}
  def IsCl (p : Params) (L : List (Fin p.n)) : Prop
  lemma clique_bound (p : Params) {v : Vars p} (hf : Feasible p v) (L : List (Fin p.n))
  lemma addTo_perm (p : Params) (v : Fin p.n) (acc : List (List (Fin p.n)))
  lemma fold_perm (p : Params) (l : List (Fin p.n))
  lemma addTo_cl (p : Params) (v : Fin p.n) (acc : List (List (Fin p.n)))
  lemma fold_cl (p : Params) (l : List (Fin p.n))
  lemma starOrder_nodup (p : Params) (e : Fin p.nP) : (starOrder p e).Nodup
  lemma starOrder_mem (p : Params) (e : Fin p.nP) : ∀ u ∈ starOrder p e, u ∈ commonP p e
  lemma star_facts (p : Params) (e : Fin p.nP)
  lemma list_bound (p : Params) {v : Vars p} (hf : Feasible p v)
  lemma star_valid (p : Params) {v : Vars p} (hf : Feasible p v) (e : Fin p.nP)
  lemma foldl_pick {α : Type*} (P : α → Prop) (f : α → α → α)
  lemma grow_inv (p : Params) : ∀ (k : ℕ) (K : List (Fin p.n)) (cand : Finset (Fin p.n)),
  lemma fold_ext (p : Params) (l : List (Fin p.n)) : ∀ K : List (Fin p.n), K.Nodup → IsCl p K →
  lemma pStep_inv (p : Params) (st : PState p) (hst : ∀ K ∈ st.out, K.Nodup ∧ IsCl p K)
  lemma part_inv (p : Params) : ∀ K ∈ partCliques p, K.Nodup ∧ IsCl p K
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Gisp

open BigOperators Finset

namespace EvoCut.Gisp.CutProof

open Classical

/-- Permanent adjacency of two nodes. -/
def adjP (p : Params) (a b : Fin p.n) : Prop :=
  ∃ e, (p.pu e = a ∧ p.pv e = b) ∨ (p.pu e = b ∧ p.pv e = a)

/-- Removable adjacency of two nodes. -/
def adjR (p : Params) (a b : Fin p.n) : Prop :=
  ∃ e, (p.ru e = a ∧ p.rv e = b) ∨ (p.ru e = b ∧ p.rv e = a)

/-- Adjacency in the permanent-plus-removable graph (Python `adjA`). -/
def adjA (p : Params) (a b : Fin p.n) : Prop := adjP p a b ∨ adjR p a b

/-- Degree of a node in `adjA`. -/
noncomputable def degA (p : Params) (u : Fin p.n) : ℕ :=
  (univ.filter (fun w => adjA p u w)).card

/-- Greedy insertion of `v` into the first clique whose members are all adjacent to it, else a new clique. -/
noncomputable def addTo (p : Params) (v : Fin p.n) : List (List (Fin p.n)) → List (List (Fin p.n))
  | [] => [[v]]
  | c :: cs => if ∀ u ∈ c, adjA p v u then (c ++ [v]) :: cs else c :: addTo p v cs

/-- Common permanent neighbours of the permanent edge `e`. -/
noncomputable def commonP (p : Params) (e : Fin p.nP) : Finset (Fin p.n) :=
  univ.filter (fun v => adjP p (p.pu e) v ∧ adjP p (p.pv e) v)

/-- The common neighbours sorted by (-|adjA v ∩ C|, v). -/
noncomputable def starOrder (p : Params) (e : Fin p.nP) : List (Fin p.n) :=
  ((List.finRange p.n).filter (fun v => decide (v ∈ commonP p e))).mergeSort
    (fun a b =>
      decide ((univ.filter (fun u => adjA p b u ∧ u ∈ commonP p e)).card
                < (univ.filter (fun u => adjA p a u ∧ u ∈ commonP p e)).card ∨
              ((univ.filter (fun u => adjA p a u ∧ u ∈ commonP p e)).card
                = (univ.filter (fun u => adjA p b u ∧ u ∈ commonP p e)).card ∧ a ≤ b)))

/-- The greedy clique partition of the common neighbours of the edge `e`. -/
noncomputable def starCliques (p : Params) (e : Fin p.nP) : List (List (Fin p.n)) :=
  (starOrder p e).foldl (fun acc v => addTo p v acc) []

/-- The gain `|C| - theta` of the edge `e`. -/
noncomputable def starGain (p : Params) (e : Fin p.nP) : ℕ :=
  (commonP p e).card - (starCliques p e).length

/-- Candidate condition: `len(C) ≥ 3` and `gain ≥ 2`. -/
noncomputable def isStarCand (p : Params) (e : Fin p.nP) : Prop :=
  3 ≤ (commonP p e).card ∧ 2 ≤ starGain p e

/-- Candidates sorted by (-gain, i, j). -/
noncomputable def starCands (p : Params) : List (Fin p.nP) :=
  ((List.finRange p.nP).filter (fun e => decide (isStarCand p e))).mergeSort
    (fun a b =>
      decide (starGain p b < starGain p a ∨
        (starGain p a = starGain p b ∧
          (p.pu a < p.pu b ∨ (p.pu a = p.pu b ∧ p.pv a ≤ p.pv b)))))

/-- The first `n` sorted candidates. -/
noncomputable def starSelected (p : Params) : List (Fin p.nP) := (starCands p).take p.n

/-- The edge-star row for the permanent edge `e`. -/
def starRow (p : Params) (s : Vars p) (e : Fin p.nP) : Prop :=
  (((starCliques p e).flatten.map (fun u => s.x u)).sum
    - ∑ r : Fin p.nR, (if ∃ c ∈ starCliques p e, p.ru r ∈ c ∧ p.rv r ∈ c then s.y r else 0)
    + ((starCliques p e).length : ℤ) * (s.x (p.pu e) + s.x (p.pv e)))
  ≤ ((starCliques p e).length : ℤ)

/-- Nodes sorted by (-degree, index). -/
noncomputable def byDeg (p : Params) : List (Fin p.n) :=
  (List.finRange p.n).mergeSort
    (fun u w => decide (degA p w < degA p u ∨ (degA p u = degA p w ∧ u ≤ w)))

/-- Greedy growth of a clique from candidates (with fuel), picking the first maximiser of `|adjA w ∩ cand|`. -/
noncomputable def grow (p : Params) : ℕ → List (Fin p.n) → Finset (Fin p.n) → List (Fin p.n)
  | 0, K, _ => K
  | k + 1, K, cand =>
    match (List.finRange p.n).filter (fun u => decide (u ∈ cand)) with
    | [] => K
    | w0 :: rest =>
      let w := rest.foldl
        (fun a b => if (univ.filter (fun u => adjA p a u ∧ u ∈ cand)).card
                        < (univ.filter (fun u => adjA p b u ∧ u ∈ cand)).card then b else a) w0
      grow p k (K ++ [w]) (cand.filter (fun u => adjA p w u))

/-- State of the partition-clique loop. -/
structure PState (p : Params) where
  assigned : Finset (Fin p.n)
  seen : Finset (Finset (Fin p.n))
  cnt : ℕ
  out : List (List (Fin p.n))

/-- One iteration of the partition-clique loop for node `v`. -/
noncomputable def pStep (p : Params) (st : PState p) (v : Fin p.n) : PState p :=
  if max 1 (p.n / 4) ≤ st.cnt then st
  else if v ∈ st.assigned then st
  else
    let K0 := grow p (p.n + 1) [v] (univ.filter (fun u => adjA p v u ∧ u ∉ st.assigned))
    let asg := st.assigned ∪ K0.toFinset
    if K0.length < 7 then { st with assigned := asg }
    else
      let K := (byDeg p).foldl
        (fun K w => if w ∈ K then K else if ∀ u ∈ K, adjA p w u then K ++ [w] else K) K0
      if K.toFinset ∈ st.seen then { st with assigned := asg }
      else { assigned := asg, seen := insert K.toFinset st.seen, cnt := st.cnt + 1,
             out := st.out ++ [K] }

/-- The cliques for which a partition-clique row is added. -/
noncomputable def partCliques (p : Params) : List (List (Fin p.n)) :=
  ((byDeg p).foldl (pStep p) ⟨∅, ∅, 0, []⟩).out

/-- The cut: edge-star rows and partition-clique rows, as added by the Python code. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ e ∈ starSelected p, starRow p v e) ∧
  (∀ K ∈ partCliques p,
    ((K.map (fun j => v.x j)).sum
      - ∑ r : Fin p.nR, (if p.ru r ∈ K ∧ p.rv r ∈ K then v.y r else 0)) ≤ 1)

private lemma adjP_symm (p : Params) {a b : Fin p.n} (h : adjP p a b) : adjP p b a := by
  obtain ⟨e, he | he⟩ := h
  · exact ⟨e, Or.inr he⟩
  · exact ⟨e, Or.inl he⟩

private lemma adjR_symm (p : Params) {a b : Fin p.n} (h : adjR p a b) : adjR p b a := by
  obtain ⟨e, he | he⟩ := h
  · exact ⟨e, Or.inr he⟩
  · exact ⟨e, Or.inl he⟩

private lemma adjA_symm (p : Params) {a b : Fin p.n} (h : adjA p a b) : adjA p b a := by
  rcases h with h | h
  · exact Or.inl (adjP_symm p h)
  · exact Or.inr (adjR_symm p h)

private lemma adjA_irrefl (p : Params) (a : Fin p.n) : ¬ adjA p a a := by
  rintro (⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
  · have := p.hP_lt e; rw [h1, h2] at this; exact lt_irrefl _ this
  · have := p.hP_lt e; rw [h1, h2] at this; exact lt_irrefl _ this
  · have := p.hR_lt e; rw [h1, h2] at this; exact lt_irrefl _ this
  · have := p.hR_lt e; rw [h1, h2] at this; exact lt_irrefl _ this

private lemma adjP_le (p : Params) {v : Vars p} (hf : Feasible p v) {a b : Fin p.n}
    (h : adjP p a b) : v.x a + v.x b ≤ 1 := by
  obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · have := hf.hperm e; rw [h1, h2] at this; exact this
  · have := hf.hperm e; rw [h1, h2] at this; linarith

private def IsCl (p : Params) (L : List (Fin p.n)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → adjA p a b

/-- A list of pairwise adjacent nodes: sum x - removed edges inside ≤ 1. -/
private lemma clique_bound (p : Params) {v : Vars p} (hf : Feasible p v) (L : List (Fin p.n))
    (hnd : L.Nodup) (hcl : IsCl p L) :
    (L.map v.x).sum - ∑ r : Fin p.nR, (if p.ru r ∈ L ∧ p.rv r ∈ L then v.y r else 0) ≤ 1 := by
  set C : Finset (Fin p.n) := L.toFinset with hC
  set T : Finset (Fin p.n) := C.filter (fun i => v.x i = 1) with hT
  set ET : Finset (Fin p.nR) := Finset.univ.filter (fun e : Fin p.nR => p.ru e ∈ T ∧ p.rv e ∈ T) with hET
  have hsx : (L.map v.x).sum = (T.card : ℤ) := by
    rw [← List.sum_toFinset _ hnd, ← hC, hT, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rcases hf.hx_bin i with h | h <;> simp [h]
  have hY : ∑ r : Fin p.nR, (if p.ru r ∈ L ∧ p.rv r ∈ L then v.y r else 0)
      = ∑ e ∈ Finset.univ.filter (fun e : Fin p.nR => p.ru e ∈ L ∧ p.rv e ∈ L), v.y e := by
    rw [Finset.sum_filter]
  have hsub : ET ⊆ Finset.univ.filter (fun e : Fin p.nR => p.ru e ∈ L ∧ p.rv e ∈ L) := by
    intro e he
    simp only [hET, Finset.mem_filter, Finset.mem_univ, true_and, hT, hC, List.mem_toFinset] at he ⊢
    exact ⟨he.1.1, he.2.1⟩
  have hy1 : ∀ e ∈ ET, v.y e = 1 := by
    intro e he
    simp only [hET, Finset.mem_filter, Finset.mem_univ, true_and, hT] at he
    have h1 := hf.hrem e
    have h2 := he.1.2
    have h3 := he.2.2
    rcases hf.hy_bin e with h | h
    · rw [h2, h3, h] at h1; omega
    · exact h
  have hsy : (ET.card : ℤ) ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin p.nR => p.ru e ∈ L ∧ p.rv e ∈ L), v.y e := by
    calc (ET.card : ℤ) = ∑ e ∈ ET, v.y e := by
          rw [Finset.sum_congr rfl hy1]; simp
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro e _ _
          rcases hf.hy_bin e with h | h <;> omega
  have hoff : T.offDiag.card ≤ (ET ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_surjOn (fun q : Fin p.nR × Bool => if q.2 then (p.ru q.1, p.rv q.1) else (p.rv q.1, p.ru q.1))
    intro ij hij
    rw [Finset.mem_coe, Finset.mem_offDiag] at hij
    obtain ⟨hi, hj, hne⟩ := hij
    have hiC : ij.1 ∈ L := List.mem_toFinset.mp (Finset.mem_filter.mp hi).1
    have hjC : ij.2 ∈ L := List.mem_toFinset.mp (Finset.mem_filter.mp hj).1
    have hxi : v.x ij.1 = 1 := (Finset.mem_filter.mp hi).2
    have hxj : v.x ij.2 = 1 := (Finset.mem_filter.mp hj).2
    have hadj : adjR p ij.1 ij.2 := by
      rcases hcl _ hiC _ hjC hne with h | h
      · have := adjP_le p hf h; omega
      · exact h
    obtain ⟨e, he | he⟩ := hadj
    · refine ⟨(e, true), ?_, ?_⟩
      · simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, hET, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        rw [he.1, he.2]; exact ⟨hi, hj⟩
      · simp [he.1, he.2]
    · refine ⟨(e, false), ?_, ?_⟩
      · simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, hET, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        rw [he.1, he.2]; exact ⟨hj, hi⟩
      · simp [he.1, he.2]
  rw [Finset.card_product, Finset.offDiag_card] at hoff
  simp only [Finset.card_univ, Fintype.card_bool] at hoff
  have hle : T.card ≤ T.card * T.card := Nat.le_mul_self _
  have hz : ((T.card * T.card - T.card : ℕ) : ℤ) = (T.card : ℤ) * T.card - T.card := by
    rw [Nat.cast_sub hle]; push_cast; ring
  have hoff' : (T.card : ℤ) * T.card - T.card ≤ 2 * ET.card := by
    have := (Nat.cast_le (α := ℤ)).mpr hoff
    rw [hz] at this; push_cast at this; linarith
  rw [hsx, hY]
  have h12 : ((T.card : ℤ) - 1) * ((T.card : ℤ) - 2) ≥ 0 := by
    rcases Nat.lt_or_ge T.card 2 with h | h
    · interval_cases T.card <;> simp
    · have : (2 : ℤ) ≤ T.card := by exact_mod_cast h
      nlinarith
  nlinarith

private lemma addTo_perm (p : Params) (v : Fin p.n) (acc : List (List (Fin p.n))) :
    (addTo p v acc).flatten.Perm (v :: acc.flatten) := by
  induction acc with
  | nil => simp [addTo]
  | cons c cs ih =>
    unfold addTo
    split_ifs with h
    · rw [List.flatten_cons, List.flatten_cons, List.append_assoc]
      exact List.perm_middle
    · rw [List.flatten_cons, List.flatten_cons]
      exact (ih.append_left c).trans List.perm_middle

private lemma fold_perm (p : Params) (l : List (Fin p.n)) :
    ∀ acc : List (List (Fin p.n)),
      (l.foldl (fun a v => addTo p v a) acc).flatten.Perm (l ++ acc.flatten) := by
  induction l with
  | nil => intro acc; simp
  | cons v l ih =>
    intro acc
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    exact ((addTo_perm p v acc).append_left l).trans List.perm_middle

private lemma addTo_cl (p : Params) (v : Fin p.n) (acc : List (List (Fin p.n)))
    (h : ∀ c ∈ acc, IsCl p c) : ∀ c ∈ addTo p v acc, IsCl p c := by
  induction acc with
  | nil =>
    intro d hd
    simp only [addTo, List.mem_singleton] at hd
    subst hd
    intro a ha b hb hab
    simp at ha hb
    exact absurd (ha.trans hb.symm) hab
  | cons c cs ih =>
    intro d hd
    unfold addTo at hd
    split_ifs at hd with hall
    · rcases List.mem_cons.mp hd with rfl | hd'
      · intro a ha b hb hab
        rw [List.mem_append, List.mem_singleton] at ha hb
        rcases ha with ha | rfl <;> rcases hb with hb | rfl
        · exact h c (List.mem_cons_self) a ha b hb hab
        · exact adjA_symm p (hall a ha)
        · exact hall b hb
        · exact absurd rfl hab
      · exact h d (List.mem_cons_of_mem _ hd')
    · rcases List.mem_cons.mp hd with rfl | hd'
      · exact h d (List.mem_cons_self)
      · exact ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) d hd'

private lemma fold_cl (p : Params) (l : List (Fin p.n)) :
    ∀ acc : List (List (Fin p.n)), (∀ c ∈ acc, IsCl p c) →
      ∀ c ∈ l.foldl (fun a v => addTo p v a) acc, IsCl p c := by
  induction l with
  | nil => intro acc h; simpa using h
  | cons v l ih =>
    intro acc h
    simp only [List.foldl_cons]
    exact ih _ (addTo_cl p v acc h)

private lemma starOrder_nodup (p : Params) (e : Fin p.nP) : (starOrder p e).Nodup := by
  unfold starOrder
  exact ((List.mergeSort_perm _ _).nodup_iff).mpr ((List.nodup_finRange _).filter _)

private lemma starOrder_mem (p : Params) (e : Fin p.nP) : ∀ u ∈ starOrder p e, u ∈ commonP p e := by
  intro u hu
  unfold starOrder at hu
  rw [(List.mergeSort_perm _ _).mem_iff] at hu
  simpa using hu

private lemma star_facts (p : Params) (e : Fin p.nP) :
    (starCliques p e).flatten.Nodup ∧ (∀ u ∈ (starCliques p e).flatten, u ∈ commonP p e) ∧
      (∀ c ∈ starCliques p e, IsCl p c) := by
  have hp := fold_perm p (starOrder p e) []
  refine ⟨?_, ?_, ?_⟩
  · unfold starCliques
    rw [hp.nodup_iff]; simpa using starOrder_nodup p e
  · intro u hu
    unfold starCliques at hu
    rw [hp.mem_iff] at hu
    exact starOrder_mem p e u (by simpa using hu)
  · exact fold_cl p _ [] (by simp)

private lemma list_bound (p : Params) {v : Vars p} (hf : Feasible p v) :
    ∀ cs : List (List (Fin p.n)), cs.flatten.Nodup → (∀ c ∈ cs, IsCl p c) →
    (cs.flatten.map v.x).sum
      - ∑ r : Fin p.nR, (if ∃ c ∈ cs, p.ru r ∈ c ∧ p.rv r ∈ c then v.y r else 0) ≤ cs.length := by
  intro cs
  induction cs with
  | nil => intro _ _; simp
  | cons c cs ih =>
    intro hnd hcl
    rw [List.flatten_cons, List.nodup_append] at hnd
    obtain ⟨hc, hcs, hdis⟩ := hnd
    have h1 := ih hcs (fun c' hc' => hcl c' (List.mem_cons_of_mem _ hc'))
    have h2 := clique_bound p hf c hc (hcl c List.mem_cons_self)
    have hpt : ∀ r : Fin p.nR,
        (if p.ru r ∈ c ∧ p.rv r ∈ c then v.y r else 0)
          + (if ∃ d ∈ cs, p.ru r ∈ d ∧ p.rv r ∈ d then v.y r else 0)
        ≤ (if ∃ d ∈ c :: cs, p.ru r ∈ d ∧ p.rv r ∈ d then v.y r else 0) := by
      intro r
      have hy0 : 0 ≤ v.y r := by rcases hf.hy_bin r with h | h <;> omega
      have hiff : (∃ d ∈ c :: cs, p.ru r ∈ d ∧ p.rv r ∈ d)
          ↔ ((p.ru r ∈ c ∧ p.rv r ∈ c) ∨ ∃ d ∈ cs, p.ru r ∈ d ∧ p.rv r ∈ d) := by simp
      by_cases hA : p.ru r ∈ c ∧ p.rv r ∈ c
      · by_cases hB : ∃ d ∈ cs, p.ru r ∈ d ∧ p.rv r ∈ d
        · exfalso
          obtain ⟨d, hd, hd1, _⟩ := hB
          exact hdis _ hA.1 _ (List.mem_flatten.mpr ⟨d, hd, hd1⟩) rfl
        · rw [if_pos hA, if_neg hB, if_pos (hiff.mpr (Or.inl hA))]; omega
      · by_cases hB : ∃ d ∈ cs, p.ru r ∈ d ∧ p.rv r ∈ d
        · rw [if_neg hA, if_pos hB, if_pos (hiff.mpr (Or.inr hB))]; omega
        · rw [if_neg hA, if_neg hB]
          have : ¬ (∃ d ∈ c :: cs, p.ru r ∈ d ∧ p.rv r ∈ d) := fun h => by
            rcases hiff.mp h with h | h
            · exact hA h
            · exact hB h
          rw [if_neg this]; omega
    have hsum := Finset.sum_le_sum (fun r (_ : r ∈ (Finset.univ : Finset (Fin p.nR))) => hpt r)
    rw [Finset.sum_add_distrib] at hsum
    rw [List.flatten_cons, List.map_append, List.sum_append, List.length_cons]
    push_cast
    linarith

private lemma star_valid (p : Params) {v : Vars p} (hf : Feasible p v) (e : Fin p.nP) :
    starRow p v e := by
  obtain ⟨hnd, hmem, hcl⟩ := star_facts p e
  have hb := list_bound p hf _ hnd hcl
  have hY : 0 ≤ ∑ r : Fin p.nR,
      (if ∃ c ∈ starCliques p e, p.ru r ∈ c ∧ p.rv r ∈ c then v.y r else 0) := by
    apply Finset.sum_nonneg
    intro r _
    have hy0 : 0 ≤ v.y r := by rcases hf.hy_bin r with h | h <;> omega
    split_ifs <;> omega
  unfold starRow
  have hθ : (0 : ℤ) ≤ ((starCliques p e).length : ℤ) := by positivity
  have hs := hf.hperm e
  have hz : ∀ i : Fin p.n, v.x i = 0 ∨ v.x i = 1 := hf.hx_bin
  have hzero : (v.x (p.pu e) = 1 ∨ v.x (p.pv e) = 1) →
      ((starCliques p e).flatten.map v.x).sum = 0 := by
    intro hone
    apply List.sum_eq_zero
    intro z hz'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz'
    have hc := hmem u hu
    simp only [commonP, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hone with h | h
    · have := adjP_le p hf hc.1; have := hz u; omega
    · have := adjP_le p hf hc.2; have := hz u; omega
  by_cases hone : v.x (p.pu e) = 1 ∨ v.x (p.pv e) = 1
  · rw [hzero hone]
    nlinarith [mul_le_mul_of_nonneg_left hs hθ]
  · push_neg at hone
    have h0 : v.x (p.pu e) = 0 := by have := hz (p.pu e); omega
    have h1 : v.x (p.pv e) = 0 := by have := hz (p.pv e); omega
    rw [h0, h1]
    linarith

private lemma foldl_pick {α : Type*} (P : α → Prop) (f : α → α → α)
    (hf : ∀ a b, P a → P b → P (f a b)) :
    ∀ (rest : List α) (a : α), P a → (∀ u ∈ rest, P u) → P (rest.foldl f a) := by
  intro rest
  induction rest with
  | nil => intro a ha _; simpa using ha
  | cons b rest ih =>
    intro a ha hr
    simp only [List.foldl_cons]
    exact ih _ (hf a b ha (hr b List.mem_cons_self)) (fun u hu => hr u (List.mem_cons_of_mem _ hu))

private lemma grow_inv (p : Params) : ∀ (k : ℕ) (K : List (Fin p.n)) (cand : Finset (Fin p.n)),
    K.Nodup → IsCl p K → (∀ w ∈ cand, ∀ u ∈ K, adjA p w u) →
    (grow p k K cand).Nodup ∧ IsCl p (grow p k K cand) := by
  intro k
  induction k with
  | zero => intro K cand h1 h2 _; simpa [grow] using ⟨h1, h2⟩
  | succ k ih =>
    intro K cand hnd hcl hc
    have key : ∀ w ∈ cand, (grow p k (K ++ [w]) (cand.filter (fun u => adjA p w u))).Nodup ∧
        IsCl p (grow p k (K ++ [w]) (cand.filter (fun u => adjA p w u))) := by
      intro w hw
      have hwK : w ∉ K := fun h => adjA_irrefl p w (hc w hw w h)
      apply ih
      · rw [List.nodup_append]
        exact ⟨hnd, by simp, by simp; exact fun a ha h => hwK (h ▸ ha)⟩
      · intro a ha b hb hab
        rw [List.mem_append, List.mem_singleton] at ha hb
        rcases ha with ha | rfl <;> rcases hb with hb | rfl
        · exact hcl a ha b hb hab
        · exact adjA_symm p (hc _ hw a ha)
        · exact hc _ hw b hb
        · exact absurd rfl hab
      · intro u hu a ha
        rw [Finset.mem_filter] at hu
        rw [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hc u hu.1 a ha
        · exact adjA_symm p hu.2
    rw [grow]
    generalize hL : (List.finRange p.n).filter (fun u => decide (u ∈ cand)) = L
    cases L with
    | nil => exact ⟨hnd, hcl⟩
    | cons w0 rest =>
      have hmem : ∀ u ∈ w0 :: rest, u ∈ cand := by
        intro u hu
        rw [← hL] at hu
        simpa using hu
      exact key _ (foldl_pick (fun u => u ∈ cand) _
        (by intro a b ha hb; split_ifs <;> assumption) rest w0
        (hmem w0 List.mem_cons_self) (fun u hu => hmem u (List.mem_cons_of_mem _ hu)))

private lemma fold_ext (p : Params) (l : List (Fin p.n)) : ∀ K : List (Fin p.n), K.Nodup → IsCl p K →
    (l.foldl (fun K w => if w ∈ K then K else if ∀ u ∈ K, adjA p w u then K ++ [w] else K) K).Nodup ∧
    IsCl p (l.foldl (fun K w => if w ∈ K then K else if ∀ u ∈ K, adjA p w u then K ++ [w] else K) K) := by
  induction l with
  | nil => intro K h1 h2; simpa using ⟨h1, h2⟩
  | cons w l ih =>
    intro K h1 h2
    simp only [List.foldl_cons]
    apply ih
    · split_ifs with ha hb
      · exact h1
      · rw [List.nodup_append]; exact ⟨h1, by simp, by simp; exact fun a ha' h => ha (h ▸ ha')⟩
      · exact h1
    · split_ifs with ha hb
      · exact h2
      · intro a ha' b hb' hab
        rw [List.mem_append, List.mem_singleton] at ha' hb'
        rcases ha' with ha' | rfl <;> rcases hb' with hb' | rfl
        · exact h2 a ha' b hb' hab
        · exact adjA_symm p (hb a ha')
        · exact hb b hb'
        · exact absurd rfl hab
      · exact h2

private lemma pStep_inv (p : Params) (st : PState p) (hst : ∀ K ∈ st.out, K.Nodup ∧ IsCl p K)
    (v : Fin p.n) : ∀ K ∈ (pStep p st v).out, K.Nodup ∧ IsCl p K := by
  intro K hK
  unfold pStep at hK
  dsimp only at hK
  split_ifs at hK
  all_goals first | exact hst K hK | skip
  simp only [List.mem_append, List.mem_singleton] at hK
  rcases hK with hK | rfl
  · exact hst K hK
  · have hg := grow_inv p (p.n + 1) [v] (univ.filter (fun u => adjA p v u ∧ u ∉ st.assigned))
      (by simp) (by
        intro a ha b hb hab
        simp at ha hb
        exact absurd (ha.trans hb.symm) hab)
      (by
        intro w hw u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton] at hw hu
        subst hu
        exact adjA_symm p hw.1)
    exact fold_ext p _ _ hg.1 hg.2

private lemma part_inv (p : Params) : ∀ K ∈ partCliques p, K.Nodup ∧ IsCl p K := by
  unfold partCliques
  have key : ∀ (l : List (Fin p.n)) (st : PState p), (∀ K ∈ st.out, K.Nodup ∧ IsCl p K) →
      ∀ K ∈ (l.foldl (pStep p) st).out, K.Nodup ∧ IsCl p K := by
    intro l
    induction l with
    | nil => intro st h; simpa using h
    | cons w l ih =>
      intro st h
      simp only [List.foldl_cons]
      exact ih _ (pStep_inv p st h w)
  exact key _ _ (by simp)

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf
  have hf' : Feasible p v := hf
  refine ⟨fun e _ => star_valid p hf' e, fun K hK => ?_⟩
  obtain ⟨hnd, hcl⟩ := part_inv p K hK
  exact clique_bound p hf' K hnd hcl
