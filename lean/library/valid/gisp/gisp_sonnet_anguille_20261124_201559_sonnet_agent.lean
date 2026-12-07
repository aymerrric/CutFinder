/- LIBRARY LABELS
name:       gisp_sonnet_anguille_20261124_201559_sonnet_agent
claim:      valid
problem:    gisp
python:     gisp_sonnet_anguille_20261124_201559_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Keep the same two-pass clique construction and the tangent rows y(K) >= t*s - t(t+1)/2, where s = sum of x over K. The rows are valid because the chosen nodes of K must be pairwise joined by removed edges, so y(K) >= s(s-1)/2, and each tangent lies below this convex function at integer s. The lift adds the steepest tangent, t = k-1, for every mixed clique of size k >= 3. This row is exact at s = k...
families:   clique of permanent edges; clique with removable edges
labels:     clique inequalities on permanent-edge conflict graph; mixed clique inequalities over permanent and removable edges; clique with removable-edge penalty (y-lifted tangent cuts); greedy-constructed maximal clique cuts
techniques: greedy clique construction maintains pairwise adjacency invariant by induction on steps; adjacency relations are symmetric so the greedy invariant is preserved on insertion; binary x values: sum over a set equals the count of nodes with x = 1; pairwise permanent-adjacent nodes cannot both have x = 1, so at most one nonzero term; if a clique has no removable edge inside, all pairs are permanent-adjacent and the clique bound applies; pairs of selected nodes in a mixed clique are either permanent-adjacent (impossible) or joined by a removable edge forcing y >= 1; injection of 2-subsets of selected nodes into removable edges gives y-sum >= choose(k,2); tangent inequality t*k - t(t+1)/2 <= k(k-1)/2 from (k-t)(k-t-1) >= 0 for integer k and t
summary:    The cut gives clique inequalities sum x <= 1 over greedily built cliques of permanent edges (and of mixed cliques with no removable edge inside), and for mixed cliques containing removable edges a family of tangent inequalities t*sum x - t(t+1)/2 <= sum of y over internal removable edges. The proof shows by induction that the greedy cliques are pairwise adjacent, then argues that selected nodes can't be permanent-adjacent so every selected pair is covered by a removable edge with y >= 1, giving sum y >= choose(k,2) which implies the tangent bound via the integer inequality (k-t)(k-t-1) >= 0.
lines:      280 (proof part 208)
prover:     sonnet agent   source: gisp_sonnet_anguille_20261124_201559_sonnet_agent   added: 2026-12-02
lemmas:
  def padj (p : Params) (a b : Fin p.n) : Prop
  def radj (p : Params) (a b : Fin p.n) : Prop
  def adjR (p : Params) (a b : Fin p.n) : Prop := padj p a b ∨ radj p a
  def isSeed (p : Params) (u : Fin p.n) : Prop
  def Cut (p : Params) (v : Vars p) : Prop
  lemma padj_symm' (p : Params) {a b : Fin p.n} (h : padj p a b) : padj p b a
  lemma adjR_symm' (p : Params) {a b : Fin p.n} (h : adjR p a b) : adjR p b a
  def Inv (p : Params) (R : Fin p.n → Fin p.n → Prop)
  lemma gstep_eq (p : Params) (R : Fin p.n → Fin p.n → Prop)
  lemma gstep_inv (p : Params) (R : Fin p.n → Fin p.n → Prop)
  lemma iter_inv (p : Params) (R : Fin p.n → Fin p.n → Prop)
  lemma gclique_pw (p : Params) (R : Fin p.n → Fin p.n → Prop)
  lemma sum_x_eq (p : Params) (v : Vars p) (hb : ∀ i, v.x i = 0 ∨ v.x i = 1)
  lemma padj_le (p : Params) (v : Vars p) (hf : Feasible p v) {a b : Fin p.n}
  lemma clique_sum (p : Params) (v : Vars p) (hf : Feasible p v) (K : Finset (Fin p.n))
  lemma choose_two_int (s : ℕ) : (2 * (s.choose 2 : ℤ)) = (s:ℤ) * s - s
  lemma tangent (p : Params) (v : Vars p) (hf : Feasible p v) (K : Finset (Fin p.n))
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Gisp

open BigOperators Finset

namespace EvoCut.Gisp.CutProof

open Classical

/-- Permanent adjacency of two nodes (the Python `padj`). -/
def padj (p : Params) (a b : Fin p.n) : Prop :=
  ∃ e : Fin p.nP, (p.pu e = a ∧ p.pv e = b) ∨ (p.pu e = b ∧ p.pv e = a)

/-- Removable adjacency of two nodes. -/
def radj (p : Params) (a b : Fin p.n) : Prop :=
  ∃ e : Fin p.nR, (p.ru e = a ∧ p.rv e = b) ∨ (p.ru e = b ∧ p.rv e = a)

/-- Adjacency by a permanent or a removable edge (the Python `adj`). -/
def adjR (p : Params) (a b : Fin p.n) : Prop := padj p a b ∨ radj p a b

/-- One greedy step: add the best candidate (first maximizer of `key` in node order) to the clique and shrink the candidates. -/
noncomputable def gstep (p : Params) (R : Fin p.n → Fin p.n → Prop)
    (key : Finset (Fin p.n) → Finset (Fin p.n) → Fin p.n → ℕ)
    (s : Finset (Fin p.n) × Finset (Fin p.n)) : Finset (Fin p.n) × Finset (Fin p.n) :=
  if h : s.2.Nonempty then
    let P := s.2.filter (fun u => ∀ w ∈ s.2, key s.1 s.2 w ≤ key s.1 s.2 u)
    let best : Fin p.n := if hT : P.Nonempty then P.min' hT else h.choose
    (insert best s.1, (s.2.filter (fun u => R best u)) \ insert best s.1)
  else s

/-- Greedy clique grown from seed `w` (iterated until the candidate set is empty, `n+1` steps suffice). -/
noncomputable def gclique (p : Params) (R : Fin p.n → Fin p.n → Prop)
    (key : Finset (Fin p.n) → Finset (Fin p.n) → Fin p.n → ℕ) (w : Fin p.n) : Finset (Fin p.n) :=
  ((gstep p R key)^[p.n + 1] ({w}, Finset.univ.filter (fun u => R w u))).1

/-- First-pass clique (permanent edges only) from seed `w`. -/
noncomputable def clique1 (p : Params) (w : Fin p.n) : Finset (Fin p.n) :=
  gclique p (padj p) (fun _ cand u => (cand.filter (fun z => padj p u z)).card) w

/-- Second-pass clique (all edges) from seed `w`, with key lexicographic encoded as a natural number. -/
noncomputable def clique2 (p : Params) (w : Fin p.n) : Finset (Fin p.n) :=
  gclique p (adjR p)
    (fun cs cand u => (cs.filter (fun z => padj p u z)).card * (p.n + 1)
      + (cand.filter (fun z => adjR p u z)).card) w

/-- Degree of a node in the union graph (`len(adj[u])`). -/
noncomputable def degR (p : Params) (u : Fin p.n) : ℕ :=
  (Finset.univ.filter (fun z => adjR p u z)).card

/-- Position of a node in `order` (sorted by decreasing degree, stable). -/
noncomputable def rankR (p : Params) (u : Fin p.n) : ℕ :=
  (Finset.univ.filter (fun z => degR p u < degR p z ∨ (degR p z = degR p u ∧ z < u))).card

/-- Whether the node is among the seeds of the second pass. -/
def isSeed (p : Params) (u : Fin p.n) : Prop :=
  if 4 ≤ p.n then (rankR p u < p.n / 2 + 1 ∨ p.n - p.n / 4 ≤ rankR p u) else True

/-- The cut: first-pass clique rows, and second-pass mixed-clique rows. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ w : Fin p.n, 3 ≤ (clique1 p w).card → ∑ u ∈ clique1 p w, v.x u ≤ 1) ∧
  (∀ w : Fin p.n, isSeed p w → 3 ≤ (clique2 p w).card →
    (¬ ∃ u : Fin p.n, 3 ≤ (clique1 p u).card ∧ clique1 p u = clique2 p w) →
    ((¬ ∃ e : Fin p.nR, p.ru e ∈ clique2 p w ∧ p.rv e ∈ clique2 p w) →
        ∑ u ∈ clique2 p w, v.x u ≤ 1) ∧
    ((∃ e : Fin p.nR, p.ru e ∈ clique2 p w ∧ p.rv e ∈ clique2 p w) →
      ∀ t : ℕ, (t = 1 ∨ t = (clique2 p w).card - 1 ∨
          (4 ≤ (clique2 p w).card ∧ t = max 1 ((clique2 p w).card / 2)) ∨
          (6 ≤ (clique2 p w).card ∧ t = max 1 (((clique2 p w).card + 1) / 3))) →
        (t : ℤ) * (∑ u ∈ clique2 p w, v.x u) - (((t * (t + 1)) / 2 : ℕ) : ℤ) ≤
          ∑ e ∈ Finset.univ.filter
              (fun e : Fin p.nR => p.ru e ∈ clique2 p w ∧ p.rv e ∈ clique2 p w), v.y e))

private lemma padj_symm' (p : Params) {a b : Fin p.n} (h : padj p a b) : padj p b a := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.symm⟩

private lemma adjR_symm' (p : Params) {a b : Fin p.n} (h : adjR p a b) : adjR p b a := by
  rcases h with h | h
  · exact Or.inl (padj_symm' p h)
  · obtain ⟨e, he⟩ := h
    exact Or.inr ⟨e, he.symm⟩

private def Inv (p : Params) (R : Fin p.n → Fin p.n → Prop)
    (s : Finset (Fin p.n) × Finset (Fin p.n)) : Prop :=
  (∀ a ∈ s.1, ∀ b ∈ s.1, a ≠ b → R a b) ∧ (∀ u ∈ s.2, ∀ c ∈ s.1, R c u)

private lemma gstep_eq (p : Params) (R : Fin p.n → Fin p.n → Prop)
    (key : Finset (Fin p.n) → Finset (Fin p.n) → Fin p.n → ℕ)
    (s : Finset (Fin p.n) × Finset (Fin p.n)) (hne : s.2.Nonempty) :
    ∃ b ∈ s.2, gstep p R key s =
      (insert b s.1, (s.2.filter (fun u => R b u)) \ insert b s.1) := by
  unfold gstep
  rw [dif_pos hne]
  refine ⟨_, ?_, rfl⟩
  split_ifs with hT
  · exact Finset.mem_of_mem_filter _ (Finset.min'_mem _ _)
  · exact hne.choose_spec

private lemma gstep_inv (p : Params) (R : Fin p.n → Fin p.n → Prop)
    (hs : ∀ a b, R a b → R b a)
    (key : Finset (Fin p.n) → Finset (Fin p.n) → Fin p.n → ℕ)
    (s : Finset (Fin p.n) × Finset (Fin p.n)) (h : Inv p R s) : Inv p R (gstep p R key s) := by
  by_cases hne : s.2.Nonempty
  · obtain ⟨b, hb, heq⟩ := gstep_eq p R key s hne
    rw [heq]
    refine ⟨?_, ?_⟩
    · intro a ha c hc hac
      rw [Finset.mem_insert] at ha hc
      rcases ha with rfl | ha <;> rcases hc with rfl | hc
      · exact absurd rfl hac
      · exact hs _ _ (h.2 _ hb c hc)
      · exact h.2 _ hb a ha
      · exact h.1 a ha c hc hac
    · intro u hu c hc
      simp only [Finset.mem_sdiff, Finset.mem_filter] at hu
      rw [Finset.mem_insert] at hc
      rcases hc with rfl | hc
      · exact hu.1.2
      · exact h.2 u hu.1.1 c hc
  · have : gstep p R key s = s := by
      unfold gstep; rw [dif_neg hne]
    rw [this]; exact h

private lemma iter_inv (p : Params) (R : Fin p.n → Fin p.n → Prop)
    (hs : ∀ a b, R a b → R b a)
    (key : Finset (Fin p.n) → Finset (Fin p.n) → Fin p.n → ℕ) :
    ∀ k (s : Finset (Fin p.n) × Finset (Fin p.n)), Inv p R s → Inv p R ((gstep p R key)^[k] s) := by
  intro k
  induction k with
  | zero => intro s h; simpa using h
  | succ k ih =>
    intro s h
    rw [Function.iterate_succ_apply]
    exact ih _ (gstep_inv p R hs key s h)

private lemma gclique_pw (p : Params) (R : Fin p.n → Fin p.n → Prop)
    (hs : ∀ a b, R a b → R b a)
    (key : Finset (Fin p.n) → Finset (Fin p.n) → Fin p.n → ℕ) (w : Fin p.n) :
    ∀ a ∈ gclique p R key w, ∀ b ∈ gclique p R key w, a ≠ b → R a b := by
  have h0 : Inv p R (({w} : Finset (Fin p.n)), Finset.univ.filter (fun u => R w u)) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    · intro u hu c hc
      simp only [Finset.mem_singleton] at hc
      subst hc
      simpa using hu
  exact (iter_inv p R hs key (p.n + 1) _ h0).1

private lemma sum_x_eq (p : Params) (v : Vars p) (hb : ∀ i, v.x i = 0 ∨ v.x i = 1)
    (K : Finset (Fin p.n)) :
    ∑ u ∈ K, v.x u = ((K.filter (fun u => v.x u = 1)).card : ℤ) := by
  rw [Finset.card_filter]; push_cast
  apply Finset.sum_congr rfl
  intro u _
  rcases hb u with h | h <;> simp [h]

private lemma padj_le (p : Params) (v : Vars p) (hf : Feasible p v) {a b : Fin p.n}
    (h : padj p a b) : v.x a + v.x b ≤ 1 := by
  obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · have := hf.hperm e; rw [h1, h2] at this; exact this
  · have := hf.hperm e; rw [h1, h2] at this; linarith

private lemma clique_sum (p : Params) (v : Vars p) (hf : Feasible p v) (K : Finset (Fin p.n))
    (hK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → padj p a b) : ∑ u ∈ K, v.x u ≤ 1 := by
  rw [sum_x_eq p v hf.hx_bin]
  have : (K.filter (fun u => v.x u = 1)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    by_contra hab
    have ha' := Finset.mem_filter.1 ha
    have hb' := Finset.mem_filter.1 hb
    have := padj_le p v hf (hK a ha'.1 b hb'.1 hab)
    omega
  exact_mod_cast this

private lemma choose_two_int (s : ℕ) : (2 * (s.choose 2 : ℤ)) = (s:ℤ) * s - s := by
  rcases s.eq_zero_or_pos with h0 | h0
  · subst h0; simp
  · have h3 : 2 * (s * (s - 1) / 2) = s * (s - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
    rw [Nat.choose_two_right]
    have h4 : (2 : ℤ) * ((s * (s - 1) / 2 : ℕ) : ℤ) = ((s * (s - 1) : ℕ) : ℤ) := by
      exact_mod_cast h3
    rw [h4]
    push_cast [Nat.cast_sub h0]
    ring

private lemma tangent (p : Params) (v : Vars p) (hf : Feasible p v) (K : Finset (Fin p.n))
    (hK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → adjR p a b) (t : ℕ) :
    (t : ℤ) * (∑ u ∈ K, v.x u) - (((t * (t + 1)) / 2 : ℕ) : ℤ) ≤
      ∑ e ∈ Finset.univ.filter (fun e : Fin p.nR => p.ru e ∈ K ∧ p.rv e ∈ K), v.y e := by
  set T := K.filter (fun u => v.x u = 1) with hT
  have hsum := sum_x_eq p v hf.hx_bin K
  rw [← hT] at hsum
  set E := Finset.univ.filter (fun e : Fin p.nR => p.ru e ∈ T ∧ p.rv e ∈ T) with hE
  have hTK : T ⊆ K := Finset.filter_subset _ _
  have hsurj : Set.SurjOn (fun e : Fin p.nR => ({p.ru e, p.rv e} : Finset (Fin p.n)))
      (↑E) (↑(Finset.powersetCard 2 T)) := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hz
    obtain ⟨hzT, hz2⟩ := hz
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hz2
    have ha : a ∈ T := hzT (by simp)
    have hb : b ∈ T := hzT (by simp)
    have haK := (Finset.mem_filter.1 ha)
    have hbK := (Finset.mem_filter.1 hb)
    rcases hK a haK.1 b hbK.1 hab with hp | ⟨e, he⟩
    · exfalso
      have := padj_le p v hf hp
      omega
    · refine ⟨e, ?_, ?_⟩
      · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [hE, h1, h2, ha, hb]
        · simp [hE, h1, h2, ha, hb]
      · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · simp [h1, h2, Finset.pair_comm]
  have hcard := Finset.card_le_card_of_surjOn _ hsurj
  rw [Finset.card_powersetCard] at hcard
  have hy1 : ∀ e ∈ E, (1 : ℤ) ≤ v.y e := by
    intro e he
    have he' := Finset.mem_filter.1 he
    have h1 := (Finset.mem_filter.1 he'.2.1).2
    have h2 := (Finset.mem_filter.1 he'.2.2).2
    have := hf.hrem e
    omega
  have hEsub : E ⊆ Finset.univ.filter (fun e : Fin p.nR => p.ru e ∈ K ∧ p.rv e ∈ K) := by
    intro e he
    have he' := Finset.mem_filter.1 he
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hTK he'.2.1, hTK he'.2.2⟩
  have hy_nn : ∀ e, 0 ≤ v.y e := by
    intro e; rcases hf.hy_bin e with h | h <;> omega
  have hY1 : (E.card : ℤ) ≤ ∑ e ∈ E, v.y e := by
    calc (E.card : ℤ) = ∑ e ∈ E, (1 : ℤ) := by simp
      _ ≤ ∑ e ∈ E, v.y e := Finset.sum_le_sum hy1
  have hY2 : ∑ e ∈ E, v.y e ≤
      ∑ e ∈ Finset.univ.filter (fun e : Fin p.nR => p.ru e ∈ K ∧ p.rv e ∈ K), v.y e :=
    Finset.sum_le_sum_of_subset_of_nonneg hEsub (fun e _ _ => hy_nn e)
  have hc : ((T.card.choose 2 : ℕ) : ℤ) ≤ (E.card : ℤ) := by exact_mod_cast hcard
  have hc2 := choose_two_int T.card
  have hq : 2 * (t * (t + 1) / 2) = t * (t + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self t).two_dvd
  have hq' : (2 : ℤ) * ((t * (t + 1) / 2 : ℕ) : ℤ) = (t : ℤ) * (t + 1) := by exact_mod_cast hq
  rw [hsum]
  have hd : (0 : ℤ) ≤ ((T.card : ℤ) - t) * ((T.card : ℤ) - t - 1) := by
    rcases le_or_gt ((T.card : ℤ) - t) 0 with h | h
    · nlinarith
    · nlinarith
  nlinarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf
  have hf' : Feasible p v := hf
  refine ⟨?_, ?_⟩
  · intro w _
    exact clique_sum p v hf' _ (gclique_pw p (padj p) (fun a b h => padj_symm' p h) _ w)
  · intro w _ _ _
    have hK : ∀ a ∈ clique2 p w, ∀ b ∈ clique2 p w, a ≠ b → adjR p a b :=
      gclique_pw p (adjR p) (fun a b h => adjR_symm' p h) _ w
    constructor
    · intro hno
      apply clique_sum p v hf'
      intro a ha b hb hab
      rcases hK a ha b hb hab with h | ⟨e, he⟩
      · exact h
      · exfalso
        apply hno
        refine ⟨e, ?_, ?_⟩
        · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1]; exact ha
          · rw [h1]; exact hb
        · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h2]; exact hb
          · rw [h2]; exact ha
    · intro _ t _
      exact tangent p v hf' _ hK t

end EvoCut.Gisp.CutProof
