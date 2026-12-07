/-
Shared lemmas, CWLP. Strong linking, fixing, counting and cover bounds; `exch` and `pref_loop_le` handle greedy loops over sorted lists.
Taken from these library proofs (with what they depend on) and compiled together:
  valid/cwlp/cwlp_muse-spark-1.3-contributor_murene_20261111_110513_sonnet_agent.lean
Copy what you need into your proof, with the definitions it uses; do not import this file.
-/
import Mathlib.Tactic
import EvoCut.Problems.Cwlp

open BigOperators Finset

namespace EvoCut.Cwlp.CutProof

/-- Total demand `Dtot`. -/
noncomputable def Dtot (p : Params) : ℝ := ∑ i : Fin p.nI, p.d i

/-- The loop `for v in us: if s >= D: break; s += v; n += 1`, returning `(s, n)`. -/
noncomputable def prefLoop (D : ℝ) : ℝ → ℕ → List ℝ → ℝ × ℕ
  | s, n, [] => (s, n)
  | s, n, v :: vs => if s ≥ D then (s, n) else prefLoop D (s + v) (n + 1) vs

/-- Greedy count of the smallest demands fitting in capacity `cap` (stops at the first failure). -/
noncomputable def greedyCount (cap : ℝ) : ℝ → List ℝ → ℕ
  | _, [] => 0
  | cum, a :: as => if cum + a ≤ cap then 1 + greedyCount cap (cum + a) as else 0

lemma x_nn (p : Params) (v : Vars p) (h : Feasible p v) (i j) : (0:ℝ) ≤ (v.x i j : ℝ) := by
  rcases h.hx_bin i j with h0 | h0 <;> simp [h0]

lemma x_le_y (p : Params) (v : Vars p) (h : Feasible p v) (i j) : v.x i j ≤ v.y j := by
  rcases h.hx_bin i j with h0 | h0 <;> rcases h.hy_bin j with h1 | h1
  · omega
  · omega
  · exfalso
    have h2 := h.hcap j
    have h3 : p.d i * (v.x i j : ℝ) ≤ ∑ k : Fin p.nI, p.d k * (v.x k j : ℝ) :=
      Finset.single_le_sum (f := fun k => p.d k * (v.x k j : ℝ))
        (fun k _ => mul_nonneg (p.hd_pos k).le (x_nn p v h k j)) (Finset.mem_univ i)
    rw [h0] at h3
    rw [h1] at h2
    have := p.hd_pos i
    simp at h2 h3
    linarith
  · omega

lemma fix_x (p : Params) (v : Vars p) (h : Feasible p v) (i j) (hd : p.u j < p.d i) :
    v.x i j ≤ 0 := by
  by_contra hc
  have h0 : v.x i j = 1 := by rcases h.hx_bin i j with h0 | h0 <;> omega
  have h2 := h.hcap j
  have h3 : p.d i * (v.x i j : ℝ) ≤ ∑ k : Fin p.nI, p.d k * (v.x k j : ℝ) :=
    Finset.single_le_sum (f := fun k => p.d k * (v.x k j : ℝ))
      (fun k _ => mul_nonneg (p.hd_pos k).le (x_nn p v h k j)) (Finset.mem_univ i)
  rw [h0] at h3
  have hu := p.hu_nn j
  have hy : (v.y j : ℝ) ≤ 1 := by
    rcases h.hy_bin j with h1 | h1 <;> simp [h1]
  simp at h3
  nlinarith

lemma exch {α : Type*} (a : α) (rest M : List α) (hM : M.Subperm (a :: rest)) (hne : M ≠ []) :
    ∃ m M'', M.Perm (m :: M'') ∧ M''.Subperm rest ∧ (m = a ∨ m ∈ rest) := by
  obtain ⟨l, hl, hs⟩ := hM
  rw [List.sublist_cons_iff] at hs
  rcases hs with hs | ⟨r, rfl, hr⟩
  · cases l with
    | nil => exact absurd (List.perm_nil.mp hl.symm) hne
    | cons m M'' =>
      refine ⟨m, M'', hl.symm, ?_, Or.inr (hs.subset (List.mem_cons_self))⟩
      exact ((List.sublist_cons_self m M'').trans hs).subperm
  · exact ⟨a, r, hl.symm, hr.subperm, Or.inl rfl⟩

lemma count_bound (p : Params) (v : Vars p) (h : Feasible p v) (T : Finset (Fin p.nI))
    (j : Fin p.nJ) (n : ℕ)
    (hn : ∀ S : Finset (Fin p.nI), S ⊆ T → ∑ i ∈ S, p.d i ≤ p.u j → S.card ≤ n) :
    ∑ i ∈ T, (v.x i j : ℝ) ≤ (n : ℝ) * (v.y j : ℝ) := by
  rcases h.hy_bin j with h1 | h1
  · rw [h1]
    simp only [Int.cast_zero, mul_zero]
    apply Finset.sum_nonpos
    intro i _
    have := x_le_y p v h i j
    have : v.x i j ≤ 0 := by omega
    exact_mod_cast this
  · rw [h1]
    set S := T.filter (fun i => v.x i j = 1) with hS
    have hsum : ∑ i ∈ T, (v.x i j : ℝ) = S.card := by
      rw [hS, Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      rcases h.hx_bin i j with h0 | h0 <;> simp [h0]
    have hd : ∑ i ∈ S, p.d i ≤ p.u j := by
      have e : ∑ i ∈ S, p.d i = ∑ i ∈ T, p.d i * (v.x i j : ℝ) := by
        rw [hS, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        rcases h.hx_bin i j with h0 | h0 <;> simp [h0]
      rw [e]
      have h2 := h.hcap j
      rw [h1] at h2
      refine le_trans ?_ (by simpa using h2)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        (fun k _ _ => mul_nonneg (p.hd_pos k).le (x_nn p v h k j))
    have := hn S (Finset.filter_subset _ _) hd
    rw [hsum]
    simp only [Int.cast_one, mul_one]
    exact_mod_cast this

lemma few_bound (p : Params) (u : ℝ) (hu : 0 ≤ u) (k : ℕ) (hk : 0 < k)
    (S : Finset (Fin p.nI)) (hS : ∀ i ∈ S, u < (k : ℝ) * p.d i)
    (hsum : ∑ i ∈ S, p.d i ≤ u) : S.card < k := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hk
  · have h1 : ∑ i ∈ S, u < ∑ i ∈ S, (k : ℝ) * p.d i := Finset.sum_lt_sum_of_nonempty hne hS
    rw [Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul] at h1
    by_contra hc
    push_neg at hc
    have hc' : (k : ℝ) ≤ S.card := by exact_mod_cast hc
    nlinarith [mul_le_mul_of_nonneg_right hc' hu, mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) k)]

lemma pair_bound (p : Params) (j : Fin p.nJ) (T : Finset (Fin p.nI))
    (hT : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → p.u j < p.d a + p.d b)
    (S : Finset (Fin p.nI)) (hS : S ⊆ T) (hsum : ∑ i ∈ S, p.d i ≤ p.u j) : S.card ≤ 1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
  have h1 : ∑ i ∈ ({a, b} : Finset (Fin p.nI)), p.d i ≤ ∑ i ∈ S, p.d i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
      (fun k _ _ => (p.hd_pos k).le)
  rw [Finset.sum_pair hab] at h1
  have := hT a (hS ha) b (hS hb) hab
  linarith

lemma pref_ge (cap : ℝ) : ∀ (L : List ℝ) (s : ℝ) (M : List ℝ), L.Pairwise (· ≤ ·) →
    (∀ x ∈ L, 0 ≤ x) → M.Subperm L → s + M.sum ≤ cap → M.length ≤ greedyCount cap s L := by
  intro L
  induction L with
  | nil =>
    intro s M _ _ hM _
    have := List.subperm_nil.mp hM
    simp [this]
  | cons a rest ih =>
    intro s M hp hnn hM hsum
    by_cases hne : M = []
    · simp [hne]
    obtain ⟨m, M'', hperm, hsub, hm⟩ := exch a rest M hM hne
    rw [List.pairwise_cons] at hp
    have ham : a ≤ m := by
      rcases hm with rfl | hm
      · exact le_rfl
      · exact hp.1 m hm
    have hnnr : ∀ x ∈ rest, 0 ≤ x := fun x hx => hnn x (List.mem_cons_of_mem _ hx)
    have hM''nn : 0 ≤ M''.sum :=
      List.sum_nonneg (fun x hx => hnnr x (hsub.subset hx))
    rw [hperm.sum_eq, List.sum_cons] at hsum
    rw [hperm.length_eq, List.length_cons]
    by_cases hc : s + a ≤ cap
    · simp only [greedyCount, if_pos hc]
      have := ih (s + a) M'' hp.2 hnnr hsub (by linarith)
      omega
    · exfalso; linarith

def openSet (p : Params) (v : Vars p) : Finset (Fin p.nJ) :=
  Finset.univ.filter (fun j => v.y j = 1)

lemma mem_openSet (p : Params) (v : Vars p) (j : Fin p.nJ) :
    j ∈ openSet p v ↔ v.y j = 1 := by
  simp [openSet]

lemma sum_y_eq (p : Params) (v : Vars p) (h : Feasible p v) :
    ∑ j, (v.y j : ℝ) = ((openSet p v).card : ℝ) := by
  rw [openSet, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rcases h.hy_bin j with h1 | h1 <;> simp [h1]

lemma sum_uy_eq (p : Params) (v : Vars p) (h : Feasible p v) :
    ∑ j, p.u j * (v.y j : ℝ) = ∑ j ∈ openSet p v, p.u j := by
  rw [openSet, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rcases h.hy_bin j with h1 | h1 <;> simp [h1]

lemma dtot_le (p : Params) (v : Vars p) (h : Feasible p v) :
    Dtot p ≤ ∑ j, p.u j * (v.y j : ℝ) := by
  have e1 : ∑ j, ∑ i, p.d i * (v.x i j : ℝ) = ∑ i, p.d i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    have := h.hassign i
    have h' : ∑ j, (v.x i j : ℝ) = 1 := by exact_mod_cast this
    rw [h']; ring
  unfold Dtot
  rw [← e1]
  exact Finset.sum_le_sum (fun j _ => h.hcap j)

lemma exists_one (p : Params) (v : Vars p) (h : Feasible p v) (i : Fin p.nI) :
    ∃ j, v.x i j = 1 := by
  by_contra hc
  push_neg at hc
  have h0 : ∑ j, v.x i j = 0 := Finset.sum_eq_zero (fun j _ => by
    rcases h.hx_bin i j with h0 | h0
    · exact h0
    · exact absurd h0 (hc j))
  have := h.hassign i
  omega

lemma sum_d_le (p : Params) (v : Vars p) (h : Feasible p v) (j : Fin p.nJ)
    (hj : v.y j = 1) (S : Finset (Fin p.nI)) (hS : ∀ i ∈ S, v.x i j = 1) :
    ∑ i ∈ S, p.d i ≤ p.u j := by
  have h2 := h.hcap j
  rw [hj] at h2
  calc ∑ i ∈ S, p.d i = ∑ i ∈ S, p.d i * (v.x i j : ℝ) :=
        Finset.sum_congr rfl (fun i hi => by rw [hS i hi]; simp)
    _ ≤ ∑ i, p.d i * (v.x i j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun k _ _ => mul_nonneg (p.hd_pos k).le (x_nn p v h k j))
    _ ≤ p.u j := by simpa using h2

lemma cover_sum (p : Params) (v : Vars p) (h : Feasible p v) (T : Finset (Fin p.nI)) :
    T.card ≤ ∑ j ∈ openSet p v, (T.filter (fun i => v.x i j = 1)).card := by
  have hsub : T ⊆ (openSet p v).biUnion (fun j => T.filter (fun i => v.x i j = 1)) := by
    intro i hi
    obtain ⟨j, hj⟩ := exists_one p v h i
    rw [Finset.mem_biUnion]
    refine ⟨j, ?_, Finset.mem_filter.mpr ⟨hi, hj⟩⟩
    rw [mem_openSet]
    have := x_le_y p v h i j
    rcases h.hy_bin j with h1 | h1 <;> omega
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

lemma cover_bound (p : Params) (v : Vars p) (h : Feasible p v) (T : Finset (Fin p.nI))
    (m : ℕ)
    (hm : ∀ j, v.y j = 1 → ∀ S ⊆ T, (∀ i ∈ S, v.x i j = 1) → S.card ≤ m) :
    T.card ≤ m * (openSet p v).card := by
  calc T.card ≤ _ := cover_sum p v h T
    _ ≤ ∑ j ∈ openSet p v, m := Finset.sum_le_sum (fun j hj =>
        hm j ((mem_openSet p v j).mp hj) _ (Finset.filter_subset _ _)
          (fun i hi => (Finset.mem_filter.mp hi).2))
    _ = m * (openSet p v).card := by simp [mul_comm]

lemma pref_loop_le (D : ℝ) : ∀ (L : List ℝ) (s : ℝ) (n : ℕ) (M : List ℝ),
    L.Pairwise (· ≥ ·) → M.Subperm L → D ≤ s + M.sum →
    (prefLoop D s n L).2 ≤ n + M.length := by
  intro L
  induction L with
  | nil => intro s n M _ _ _; simp [prefLoop]
  | cons a rest ih =>
    intro s n M hp hM hsum
    by_cases hc : s ≥ D
    · simp [prefLoop, hc]
    have hne : M ≠ [] := by
      rintro rfl
      simp at hsum
      linarith
    obtain ⟨m, M'', hperm, hsub, hm⟩ := exch a rest M hM hne
    rw [List.pairwise_cons] at hp
    have ham : m ≤ a := by
      rcases hm with rfl | hm
      · exact le_rfl
      · exact hp.1 m hm
    rw [hperm.sum_eq, List.sum_cons] at hsum
    rw [hperm.length_eq, List.length_cons]
    simp only [prefLoop, if_neg hc]
    have := ih (s + a) (n + 1) M'' hp.2 hsub (by linarith)
    omega

end EvoCut.Cwlp.CutProof
