/-
Shared lemmas, GISP. Conflict rows, clique rows (permanent edges), greedy cliques are cliques, rows on cliques of removable edges.
Taken from these library proofs (with what they depend on) and compiled together:
  valid/gisp/gisp_sonnet_anguille_20261124_201559_sonnet_agent.lean
  valid/gisp/gisp_sonnet-recall_brochet_20261124_010520_sonnet_agent.lean
Copy what you need into your proof, with the definitions it uses; do not import this file.
-/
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

lemma padj_symm' (p : Params) {a b : Fin p.n} (h : padj p a b) : padj p b a := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.symm⟩

lemma adjR_symm' (p : Params) {a b : Fin p.n} (h : adjR p a b) : adjR p b a := by
  rcases h with h | h
  · exact Or.inl (padj_symm' p h)
  · obtain ⟨e, he⟩ := h
    exact Or.inr ⟨e, he.symm⟩

def Inv (p : Params) (R : Fin p.n → Fin p.n → Prop)
    (s : Finset (Fin p.n) × Finset (Fin p.n)) : Prop :=
  (∀ a ∈ s.1, ∀ b ∈ s.1, a ≠ b → R a b) ∧ (∀ u ∈ s.2, ∀ c ∈ s.1, R c u)

lemma gstep_eq (p : Params) (R : Fin p.n → Fin p.n → Prop)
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

lemma gstep_inv (p : Params) (R : Fin p.n → Fin p.n → Prop)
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

lemma iter_inv (p : Params) (R : Fin p.n → Fin p.n → Prop)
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

lemma gclique_pw (p : Params) (R : Fin p.n → Fin p.n → Prop)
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

lemma sum_x_eq (p : Params) (v : Vars p) (hb : ∀ i, v.x i = 0 ∨ v.x i = 1)
    (K : Finset (Fin p.n)) :
    ∑ u ∈ K, v.x u = ((K.filter (fun u => v.x u = 1)).card : ℤ) := by
  rw [Finset.card_filter]; push_cast
  apply Finset.sum_congr rfl
  intro u _
  rcases hb u with h | h <;> simp [h]

lemma padj_le (p : Params) (v : Vars p) (hf : Feasible p v) {a b : Fin p.n}
    (h : padj p a b) : v.x a + v.x b ≤ 1 := by
  obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · have := hf.hperm e; rw [h1, h2] at this; exact this
  · have := hf.hperm e; rw [h1, h2] at this; linarith

lemma clique_sum (p : Params) (v : Vars p) (hf : Feasible p v) (K : Finset (Fin p.n))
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

lemma choose_two_int (s : ℕ) : (2 * (s.choose 2 : ℤ)) = (s:ℤ) * s - s := by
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

lemma tangent (p : Params) (v : Vars p) (hf : Feasible p v) (K : Finset (Fin p.n))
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

open Classical

lemma foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) (l : List α) :
    ∀ b : β, P b → (∀ b, ∀ a ∈ l, P b → P (f b a)) → P (l.foldl f b) := by
  induction l with
  | nil => intro b hb _; simpa using hb
  | cons a l ih =>
    intro b hb hf
    exact ih _ (hf b a (by simp) hb) (fun b a' ha' => hf b a' (by simp [ha']))

end EvoCut.Gisp.CutProof
