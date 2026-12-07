/-
Shared lemmas, CORRIDOR. The bought cells are connected to the root (from the flow rows); hop distances, neighbours, budget.
Taken from these library proofs (with what they depend on) and compiled together:
  valid/corridor/corridor_muse-spark-1.3-contributor_sole_20261114_215531_sonnet_agent.lean
Copy what you need into your proof, with the definitions it uses; do not import this file.
-/
import Mathlib.Tactic
import EvoCut.Problems.Corridor

open BigOperators Finset

namespace EvoCut.Corridor.CutProof

open Classical

/-- Two cells are joined by an edge (either order). -/
def adjR (p : Params) (a b : Fin p.n) : Prop :=
  ∃ e, (p.eu e = a ∧ p.ev e = b) ∨ (p.ev e = a ∧ p.eu e = b)

/-- There is a walk of exactly k edges from a to b. -/
def walkLen (p : Params) : ℕ → Fin p.n → Fin p.n → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ∃ c, adjR p a c ∧ walkLen p k c b

/-- BFS hop distance from c to w (10^9 if unreachable, as the Python default). -/
noncomputable def hd (p : Params) (c w : Fin p.n) : ℕ :=
  if ∃ k, walkLen p k c w then sInf {k | walkLen p k c w} else 10 ^ 9

/-- Greedy count of the cheapest costs fitting in the budget. -/
noncomputable def cntGreedy (b : ℝ) : ℝ → List ℝ → ℕ
  | _, [] => 0
  | t, c :: l => if t + c ≤ b + 1e-9 then 1 + cntGreedy b (t + c) l else 0

lemma adjR_symm' {p : Params} {a b : Fin p.n} (h : adjR p a b) : adjR p b a := by
  obtain ⟨e, he⟩ := h
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨e, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨e, Or.inl ⟨h2, h1⟩⟩

lemma arc_adj (p : Params) (a : Arc p) : adjR p (tail p a) (head p a) := by
  unfold tail head
  split_ifs
  · exact ⟨a.1, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨a.1, Or.inl ⟨rfl, rfl⟩⟩

lemma walkLen_snoc {p : Params} : ∀ (k : ℕ) {a b c : Fin p.n},
    walkLen p k a b → adjR p b c → walkLen p (k + 1) a c
  | 0, a, b, c, h, hbc => by
      have h' : a = b := h
      subst h'
      exact ⟨c, hbc, rfl⟩
  | k + 1, a, b, c, ⟨d, had, hdb⟩, hbc => ⟨d, had, walkLen_snoc k hdb hbc⟩

lemma hd_spec {p : Params} {c w : Fin p.n} (h : ∃ k, walkLen p k c w) :
    walkLen p (hd p c w) c w ∧ ∀ k, walkLen p k c w → hd p c w ≤ k := by
  have hd_eq : hd p c w = sInf {k | walkLen p k c w} := by unfold hd; rw [if_pos h]
  rw [hd_eq]
  exact ⟨Nat.sInf_mem h, fun k hk => Nat.sInf_le hk⟩

lemma hd_succ {p : Params} {c w w' : Fin p.n} (h : ∃ k, walkLen p k c w)
    (hadj : adjR p w w') : hd p c w' ≤ hd p c w + 1 := by
  have hs := hd_spec h
  have h2 : ∃ k, walkLen p k c w' := ⟨_, walkLen_snoc _ hs.1 hadj⟩
  exact (hd_spec h2).2 _ (walkLen_snoc _ hs.1 hadj)

lemma hd_self {p : Params} (c : Fin p.n) : hd p c c = 0 := by
  have := (hd_spec (p := p) (c := c) (w := c) ⟨0, rfl⟩).2 0 rfl
  omega

/-- Adjacent cells that are both bought. -/
def Rb (p : Params) (v : Vars p) (a b : Fin p.n) : Prop :=
  v.x a = 1 ∧ v.x b = 1 ∧ adjR p a b

lemma Rb_symm {p : Params} {v : Vars p} : Symmetric (Rb p v) :=
  fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, adjR_symm' h3⟩

lemma rtg_symm {p : Params} {v : Vars p} {a b : Fin p.n}
    (h : Relation.ReflTransGen (Rb p v) a b) : Relation.ReflTransGen (Rb p v) b a :=
  Relation.ReflTransGen.symmetric Rb_symm h

lemma walk_of_rtg {p : Params} {v : Vars p} {a b : Fin p.n}
    (h : Relation.ReflTransGen (Rb p v) a b) : ∃ k, walkLen p k a b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, walkLen_snoc k hk hbc.2.2⟩

lemma ivt {p : Params} {v : Vars p} {a w : Fin p.n} (ha : v.x a = 1)
    (h : Relation.ReflTransGen (Rb p v) a w) :
    ∀ j ≤ hd p a w, ∃ u, v.x u = 1 ∧ hd p a u = j := by
  induction h with
  | refl => intro j hj; rw [hd_self] at hj; exact ⟨a, ha, by rw [hd_self]; omega⟩
  | @tail b c hab hbc ih =>
    intro j hj
    by_cases hjb : j ≤ hd p a b
    · exact ih j hjb
    · have := hd_succ (walk_of_rtg hab) hbc.2.2
      exact ⟨c, hbc.2.1, by omega⟩

lemma card_ge {p : Params} {v : Vars p} {a w : Fin p.n} (ha : v.x a = 1)
    (h : Relation.ReflTransGen (Rb p v) a w) :
    hd p a w + 1 ≤ (Finset.univ.filter (fun i => v.x i = 1)).card := by
  have hsub : Finset.range (hd p a w + 1) ⊆
      (Finset.univ.filter (fun i => v.x i = 1)).image (hd p a) := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨u, hu, hu2⟩ := ivt ha h j (by omega)
    exact Finset.mem_image.2 ⟨u, by simp [hu], hu2⟩
  calc hd p a w + 1 = (Finset.range (hd p a w + 1)).card := by simp
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le

lemma x_nn {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n) :
    (0 : ℝ) ≤ (v.x i : ℝ) := by
  rcases h.hx_bin i with h0 | h0 <;> simp [h0]

lemma x_le_one {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n) :
    (v.x i : ℝ) ≤ 1 := by
  rcases h.hx_bin i with h0 | h0 <;> simp [h0]

lemma root_bought {p : Params} {v : Vars p} (h : Feasible p v) : v.x (root p) = 1 :=
  h.hreserve ⟨0, p.hnR⟩

lemma flow_out {p : Params} {v : Vars p} (h : Feasible p v) (a : Arc p) :
    v.f a ≤ (p.n : ℝ) * (v.x (tail p a) : ℝ) := by
  rcases h.hx_bin (tail p a) with h0 | h1
  · rw [h0]
    simp only [Int.cast_zero, mul_zero]
    have hbal := h.hbalance (tail p a)
    have hne : tail p a ≠ root p := by
      intro he; have := root_bought h; rw [← he, h0] at this; exact absurd this (by norm_num)
    rw [if_neg hne, h0] at hbal
    have hin : ∑ a' ∈ Finset.univ.filter (fun a' : Arc p => head p a' = tail p a), v.f a' = 0 := by
      apply Finset.sum_eq_zero
      intro a' ha'
      rw [Finset.mem_filter] at ha'
      have h1 := h.harc a'
      rw [ha'.2, h0] at h1
      simp only [Int.cast_zero, mul_zero] at h1
      exact le_antisymm h1 (h.hf_nn a')
    rw [hin] at hbal
    simp only [Int.cast_zero, zero_add, add_zero] at hbal
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => h.hf_nn a')).1 hbal.symm a
      (by simp)
    exact le_of_eq hz
  · rw [h1]
    have := h.harc a
    have h2 := x_le_one h (head p a)
    have hn : (0 : ℝ) ≤ p.n := Nat.cast_nonneg _
    simp only [Int.cast_one, mul_one]
    nlinarith [x_nn h (head p a)]

lemma connected {p : Params} {v : Vars p} (h : Feasible p v) (w : Fin p.n)
    (hw : v.x w = 1) : Relation.ReflTransGen (Rb p v) (root p) w := by
  by_contra hcon
  set T : Finset (Fin p.n) := Finset.univ.filter
    (fun w => v.x w = 1 ∧ ¬ Relation.ReflTransGen (Rb p v) (root p) w) with hT
  have hw0T : w ∈ T := by simp [hT, hw, hcon]
  have hroot : root p ∉ T := by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
    intro _; exact Relation.ReflTransGen.refl
  have hsum : ∀ (g : Arc p → Fin p.n) (f : Arc p → ℝ),
      ∑ j ∈ T, ∑ a ∈ Finset.univ.filter (fun a => g a = j), f a =
        ∑ a ∈ Finset.univ.filter (fun a => g a ∈ T), f a := by
    intro g f
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases ha : g a ∈ T
    · rw [Finset.sum_eq_single (g a)]
      · simp [ha]
      · intro b _ hb; simp [Ne.symm hb]
      · intro hn; exact absurd ha hn
    · simp only [ha, if_false]
      apply Finset.sum_eq_zero
      intro b hb
      have : g a ≠ b := fun he => ha (he ▸ hb)
      simp [this]
  have hbal : ∑ j ∈ T, ((∑ a ∈ Finset.univ.filter (fun a : Arc p => head p a = j), v.f a) +
      (if j = root p then v.y else 0)) = ∑ j ∈ T, ((v.x j : ℝ) +
      ∑ a ∈ Finset.univ.filter (fun a : Arc p => tail p a = j), v.f a) :=
    Finset.sum_congr rfl (fun j _ => h.hbalance j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hbal
  have hroot0 : ∑ j ∈ T, (if j = root p then v.y else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    rintro rfl
    exact hroot hj
  rw [hroot0, hsum, hsum] at hbal
  have hle : ∑ a ∈ Finset.univ.filter (fun a : Arc p => head p a ∈ T), v.f a ≤
      ∑ a ∈ Finset.univ.filter (fun a : Arc p => tail p a ∈ T), v.f a := by
    calc _ = ∑ a ∈ Finset.univ.filter (fun a : Arc p => head p a ∈ T ∧ tail p a ∈ T), v.f a := by
          symm
          apply Finset.sum_subset
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.1
          · intro a ha hn
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at ha hn
            have hht : head p a ∈ T := ha
            have htt : tail p a ∉ T := hn hht
            have hxt : v.x (tail p a) = 0 := by
              rcases h.hx_bin (tail p a) with h0 | h1
              · exact h0
              · exfalso
                have hr : Relation.ReflTransGen (Rb p v) (root p) (tail p a) := by
                  by_contra hnr
                  exact htt (by simp [hT, h1, hnr])
                have hhx : v.x (head p a) = 1 := by
                  simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hht
                  exact hht.1
                have : Relation.ReflTransGen (Rb p v) (root p) (head p a) :=
                  hr.tail ⟨h1, hhx, arc_adj p a⟩
                simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hht
                exact hht.2 this
            have := flow_out h a
            rw [hxt] at this
            simp only [Int.cast_zero, mul_zero] at this
            exact le_antisymm this (h.hf_nn a)
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2
          · intro a _ _; exact h.hf_nn a
  have hxT : ∑ j ∈ T, (v.x j : ℝ) = T.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj.1]
  have hpos : (0 : ℝ) < T.card := by
    exact_mod_cast Finset.card_pos.2 ⟨w, hw0T⟩
  linarith

lemma conn2 {p : Params} {v : Vars p} (h : Feasible p v) {a b : Fin p.n}
    (ha : v.x a = 1) (hb : v.x b = 1) : Relation.ReflTransGen (Rb p v) a b :=
  (rtg_symm (connected h a ha)).trans (connected h b hb)

lemma bought_nbr {p : Params} {v : Vars p} (h : Feasible p v) {a b : Fin p.n}
    (ha : v.x a = 1) (hb : v.x b = 1) (hab : a ≠ b) : ∃ c, v.x c = 1 ∧ adjR p a c := by
  rcases (conn2 h ha hb).cases_head with he | ⟨c, hc, _⟩
  · exact absurd he hab
  · exact ⟨c, hc.2.1, hc.2.2⟩

lemma leaves {p : Params} {v : Vars p} {S : Fin p.n → Prop} {a z : Fin p.n}
    (haS : S a) (hz : ¬ S z) (h : Relation.ReflTransGen (Rb p v) a z) :
    ∃ b u, S b ∧ ¬ S u ∧ Rb p v b u := by
  revert hz
  induction h with
  | refl => intro hz; exact absurd haS hz
  | @tail b c hab hbc ih =>
    intro hz
    by_cases hb : S b
    · exact ⟨b, c, hb, hz, hbc⟩
    · exact ih hb

lemma y_eq {p : Params} {v : Vars p} (h : Feasible p v) :
    v.y = ((Finset.univ.filter (fun i => v.x i = 1)).card : ℝ) := by
  rw [h.hsource, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  rcases h.hx_bin i with h0 | h0 <;> simp [h0]

lemma budget_B {p : Params} {v : Vars p} (h : Feasible p v) :
    ∑ i ∈ Finset.univ.filter (fun i => v.x i = 1), p.cost i ≤ p.budget := by
  have := h.hbudget
  rw [Finset.sum_filter]
  calc _ = ∑ i, p.cost i * (v.x i : ℝ) :=
        Finset.sum_congr rfl (fun i _ => by rcases h.hx_bin i with h0 | h0 <;> simp [h0])
    _ ≤ _ := this

lemma greedy_le (b : ℝ) : ∀ (L : List ℝ), (∀ x ∈ L, 0 ≤ x) → L.Pairwise (· ≤ ·) →
    ∀ (t : ℝ) (M : Multiset ℝ),
    (∀ m ∈ M, 0 ≤ m) → M ≤ (L : Multiset ℝ) → t + M.sum ≤ b + 1e-9 →
    Multiset.card M ≤ cntGreedy b t L := by
  intro L
  induction L with
  | nil =>
    intro _ _ t M _ hM _
    have : M = 0 := by simpa using hM
    simp [this, cntGreedy]
  | cons c L ih =>
    intro hL0 hsorted t M hnn hM hsum
    have hc0 : 0 ≤ c := hL0 c (List.mem_cons_self ..)
    rw [List.pairwise_cons] at hsorted
    by_cases hM0 : M = 0
    · simp [hM0]
    obtain ⟨M', hcard, hcM, hle, hsum', hnn'⟩ : ∃ M' : Multiset ℝ, Multiset.card M' = Multiset.card M ∧
        c ∈ M' ∧ M' ≤ ((c :: L : List ℝ) : Multiset ℝ) ∧ M'.sum ≤ M.sum ∧ ∀ m ∈ M', 0 ≤ m := by
      by_cases hc : c ∈ M
      · exact ⟨M, rfl, hc, hM, le_rfl, hnn⟩
      · obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hM0
        have hML : M ≤ (L : Multiset ℝ) := by
          have : M ≤ c ::ₘ (L : Multiset ℝ) := hM
          exact (Multiset.le_cons_of_notMem hc).1 this
        have hmL : m ∈ L := by
          have := Multiset.mem_of_le hML hm
          exact_mod_cast this
        have hcm : c ≤ m := hsorted.1 m hmL
        have hm0 := hnn m hm
        refine ⟨c ::ₘ M.erase m, ?_, Multiset.mem_cons_self _ _, ?_, ?_, ?_⟩
        · rw [Multiset.card_cons, Multiset.card_erase_of_mem hm, Nat.pred_eq_sub_one]
          have := Multiset.card_pos_iff_exists_mem.2 ⟨m, hm⟩
          omega
        · exact Multiset.cons_le_cons c ((Multiset.erase_le m M).trans hML)
        · rw [Multiset.sum_cons]
          have := Multiset.sum_erase hm
          linarith
        · intro x hx
          rw [Multiset.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hc0
          · exact hnn x (Multiset.mem_of_mem_erase hx)
    have hE : M'.erase c ≤ (L : Multiset ℝ) := by
      rw [Multiset.erase_le_iff_le_cons]; exact hle
    have hEs : M'.sum = c + (M'.erase c).sum := (Multiset.sum_erase hcM).symm
    have hEnn : 0 ≤ (M'.erase c).sum :=
      Multiset.sum_nonneg (fun x hx => hnn' x (Multiset.mem_of_mem_erase hx))
    have hfit : t + c ≤ b + 1e-9 := by linarith
    have h1 := ih (fun x hx => hL0 x (List.mem_cons_of_mem _ hx)) hsorted.2 (t + c) (M'.erase c)
      (fun x hx => hnn' x (Multiset.mem_of_mem_erase hx)) hE (by linarith)
    have hc2 : Multiset.card (M'.erase c) = Multiset.card M' - 1 := by
      rw [Multiset.card_erase_of_mem hcM, Nat.pred_eq_sub_one]
    have hpos := Multiset.card_pos_iff_exists_mem.2 ⟨c, hcM⟩
    show Multiset.card M ≤ if t + c ≤ b + 1e-9 then 1 + cntGreedy b (t + c) L else 0
    rw [if_pos hfit]
    omega

end EvoCut.Corridor.CutProof
