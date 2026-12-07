/-
Shared lemmas, TSP. Tour structure from the model's rows (successor map, MTZ positions, subtour rows, the objective as a sum over the tour).
Taken from these library proofs (with what they depend on) and compiled together:
  valid/tsp/best_muse_cut_opus_agent.lean
  valid/tsp/tsp_sonnet_hibou_20261122_152711_sonnet_agent.lean
Copy what you need into your proof, with the definitions it uses; do not import this file.
-/
import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

section Tour

variable {p : Params} {v : Vars p}

/-- In a 0/1 family that sums to 1, at most one entry is 1. -/
lemma eq_zero_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
    (hsum : ∑ k, f k = 1) {a b : Fin n} (hab : a ≠ b) (ha : f a = 1) : f b = 0 := by
  rcases hbin b with hb | hb
  · exact hb
  · exfalso
    have hnn : ∀ k : Fin n, 0 ≤ f k := fun k => by rcases hbin k with h | h <;> omega
    have hle : ∑ k ∈ ({a, b} : Finset (Fin n)), f k ≤ ∑ k, f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hnn k)
    rw [Finset.sum_pair hab] at hle
    omega

lemma ex_one (h : Feasible p v) (i : Fin p.n) : ∃ j, v.x i j = 1 := by
  by_contra hne
  push_neg at hne
  have h0 : ∑ k, v.x i k = 0 :=
    Finset.sum_eq_zero (fun k _ => (h.hx_bin i k).resolve_right (hne k))
  have := h.hout i
  omega

/-- The successor of `i` on the tour. -/
noncomputable def nxt (h : Feasible p v) (i : Fin p.n) : Fin p.n := (ex_one h i).choose

lemma x_nxt (h : Feasible p v) (i : Fin p.n) : v.x i (nxt h i) = 1 :=
  (ex_one h i).choose_spec

lemma x_eq (h : Feasible p v) (i j : Fin p.n) :
    v.x i j = if j = nxt h i then 1 else 0 := by
  split_ifs with hj
  · rw [hj]; exact x_nxt h i
  · exact eq_zero_of_sum_one (f := fun k => v.x i k) (h.hx_bin i) (h.hout i) (Ne.symm hj)
      (x_nxt h i)

lemma xr_eq (h : Feasible p v) (i j : Fin p.n) :
    (v.x i j : ℝ) = if j = nxt h i then 1 else 0 := by
  rw [x_eq h i j]; split_ifs <;> simp

lemma nxt_ne (h : Feasible p v) (i : Fin p.n) : nxt h i ≠ i := by
  intro e
  have h1 := x_nxt h i
  rw [e, h.hx_self i] at h1
  exact absurd h1 (by norm_num)

lemma nxt_inj (h : Feasible p v) : Function.Injective (nxt h) := by
  intro i k e
  by_contra hik
  have h1 := x_nxt h i
  have h2 := x_nxt h k
  rw [e] at h1
  have := eq_zero_of_sum_one (f := fun a => v.x a (nxt h k)) (fun a => h.hx_bin a _)
    (h.hin _) hik h1
  simp only at this
  omega

lemma nxt_bij (h : Feasible p v) : Function.Bijective (nxt h) :=
  (nxt_inj h).bijective_of_finite

/-- Exact positions: `u` grows by one along every arc not entering the depot, and the city
entering the depot has position `n`. -/
lemma tele (h : Feasible p v) :
    (∀ i, nxt h i ≠ depot p → v.u (nxt h i) = v.u i + 1) ∧
    (∀ i, nxt h i = depot p → v.u i = p.n) := by
  set g : Fin p.n → ℤ := fun i =>
    if nxt h i = depot p then 0 else v.u (nxt h i) - v.u i - 1 with hg
  have gnn : ∀ i, 0 ≤ g i := by
    intro i
    simp only [hg]
    split_ifs with hj
    · exact le_refl _
    · by_cases hi : i = depot p
      · have h2 := h.hu_lo _ hj
        rw [hi] at h2 ⊢; rw [h.hu_depot]; omega
      · have hm := h.hmtz i (nxt h i) hi hj (nxt_ne h i).symm
        rw [x_nxt h i] at hm
        omega
  obtain ⟨i0, hi0⟩ := (nxt_bij h).2 (depot p)
  have hsum : ∑ i, (v.u (nxt h i) - v.u i - 1) = - (p.n : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Fintype.sum_bijective (nxt h) (nxt_bij h) (fun i => v.u (nxt h i)) v.u (fun _ => rfl)]
    simp
  have hsplit : ∀ i, v.u (nxt h i) - v.u i - 1 =
      g i + (if nxt h i = depot p then v.u (nxt h i) - v.u i - 1 else 0) := by
    intro i; simp only [hg]; split_ifs <;> ring
  have hsingle : ∑ i, (if nxt h i = depot p then v.u (nxt h i) - v.u i - 1 else 0) =
      v.u (depot p) - v.u i0 - 1 := by
    rw [Finset.sum_eq_single i0]
    · rw [if_pos hi0, hi0]
    · intro b _ hb
      rw [if_neg]
      intro e
      exact hb (nxt_inj h (e.trans hi0.symm))
    · intro hh; exact absurd (mem_univ _) hh
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib, hsingle,
    h.hu_depot] at hsum
  have hi0d : i0 ≠ depot p := by
    intro e; rw [e] at hi0; exact nxt_ne h _ hi0
  have hhi := h.hu_hi i0 hi0d
  have hgs : 0 ≤ ∑ i, g i := Finset.sum_nonneg (fun i _ => gnn i)
  have hg0 : ∑ i, g i = 0 := by omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => gnn i)).1 hg0
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := hall i (mem_univ _)
    simp only [hg, if_neg hi] at this
    omega
  · have : i = i0 := nxt_inj h (hi.trans hi0.symm)
    rw [this]; omega

lemma u_nxt (h : Feasible p v) {i : Fin p.n} (hi : nxt h i ≠ depot p) :
    v.u (nxt h i) = v.u i + 1 := (tele h).1 i hi

lemma u_last (h : Feasible p v) {i : Fin p.n} (hi : nxt h i = depot p) :
    v.u i = p.n := (tele h).2 i hi

/-- A nonempty set closed under the successor contains every city. -/
lemma closed_card (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
    (hcl : ∀ a ∈ S, nxt h a ∈ S) : p.n ≤ S.card := by
  obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S v.u hne
  have hD : depot p ∈ S := by
    by_contra hD
    have hk1 := hcl k hkS
    have hne' : nxt h k ≠ depot p := fun e => hD (e ▸ hk1)
    have := hkmax _ hk1
    rw [u_nxt h hne'] at this
    omega
  have hall : ∀ t : ℕ, t < p.n → ∃ a ∈ S, v.u a = (t : ℤ) + 1 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨depot p, hD, by rw [h.hu_depot]; simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨a, haS, hua⟩ := ih (by omega)
      have hna : nxt h a ≠ depot p := by
        intro e; have := u_last h e; omega
      refine ⟨nxt h a, hcl a haS, ?_⟩
      rw [u_nxt h hna, hua]; push_cast; ring
  have hsub : Finset.range p.n ⊆ S.image (fun a => (v.u a - 1).toNat) := by
    intro t ht
    rw [Finset.mem_range] at ht
    obtain ⟨a, haS, hua⟩ := hall t ht
    exact Finset.mem_image.2 ⟨a, haS, by rw [hua]; simp⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa using this

lemma inner_sum (h : Feasible p v) (S : Finset (Fin p.n)) (a : Fin p.n) :
    ∑ b ∈ S.filter (fun b => b ≠ a), v.x a b = if nxt h a ∈ S then 1 else 0 := by
  simp_rw [x_eq h a]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_filter, nxt_ne h a]

/-- At most `|S| - 1` arcs inside a nonempty set of fewer than `n` cities. -/
lemma dfj (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
    (hlt : S.card < p.n) :
    ∑ a ∈ S, ∑ b ∈ S.filter (fun b => b ≠ a), v.x a b ≤ (S.card : ℤ) - 1 := by
  rw [Finset.sum_congr rfl (fun a _ => inner_sum h S a), Finset.sum_boole]
  have hss : S.filter (fun a => nxt h a ∈ S) ⊂ S := by
    refine Finset.filter_ssubset.2 ?_
    by_contra hall
    push_neg at hall
    have := closed_card h S hne hall
    omega
  have := Finset.card_lt_card hss
  have : ((S.filter (fun a => nxt h a ∈ S)).card : ℤ) < S.card := by exact_mod_cast this
  omega

lemma no2 (h : Feasible p v) (i : Fin p.n) : nxt h (nxt h i) ≠ i := by
  intro e
  have hcl : ∀ a ∈ ({i, nxt h i} : Finset (Fin p.n)), nxt h a ∈ ({i, nxt h i} : Finset _) := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha ⊢
    rcases ha with rfl | rfl
    · right; rfl
    · left; exact e
  have := closed_card h _ ⟨i, by simp⟩ hcl
  have h2 : ({i, nxt h i} : Finset (Fin p.n)).card ≤ 2 := Finset.card_le_two
  have := p.hn
  omega

/-- The predecessor of `i` on the tour. -/
noncomputable def prv (h : Feasible p v) (i : Fin p.n) : Fin p.n :=
  Function.surjInv (nxt_bij h).2 i

lemma nxt_prv (h : Feasible p v) (i : Fin p.n) : nxt h (prv h i) = i :=
  Function.surjInv_eq (nxt_bij h).2 i

lemma xr_eq' (h : Feasible p v) (i j : Fin p.n) :
    (v.x j i : ℝ) = if j = prv h i then 1 else 0 := by
  rw [xr_eq h j i]
  by_cases e : j = prv h i
  · rw [if_pos e, if_pos (by rw [e, nxt_prv])]
  · rw [if_neg e, if_neg]
    intro e2
    exact e (nxt_inj h (by rw [nxt_prv, ← e2]))

lemma prv_ne (h : Feasible p v) (i : Fin p.n) : prv h i ≠ i := by
  intro e
  have := nxt_prv h i
  rw [e] at this
  exact nxt_ne h i this

lemma nxt_ne_prv (h : Feasible p v) (i : Fin p.n) : nxt h i ≠ prv h i := by
  intro e
  have := no2 h (prv h i)
  rw [nxt_prv, ← e] at this
  exact this rfl

/-- Row sum over `j ≠ i`. -/
lemma row_sum (h : Feasible p v) (i : Fin p.n) (g : Fin p.n → ℝ) :
    ∑ j ∈ univ.filter (fun j => j ≠ i), g j * (v.x i j : ℝ) = g (nxt h i) := by
  simp_rw [xr_eq h i, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [nxt_ne h i]

lemma col_sum (h : Feasible p v) (i : Fin p.n) (g : Fin p.n → ℝ) :
    ∑ j ∈ univ.filter (fun j => j ≠ i), g j * (v.x j i : ℝ) = g (prv h i) := by
  simp_rw [xr_eq' h i, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [prv_ne h i]

end Tour

section Global

variable {p : Params} {v : Vars p}

lemma obj_eq (h : Feasible p v) : obj p v = ∑ i, p.c i (nxt h i) := by
  unfold obj
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp_rw [xr_eq h i, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

lemma obj_eq' (h : Feasible p v) : obj p v = ∑ i, p.c (prv h i) i := by
  rw [obj_eq h]
  refine Fintype.sum_bijective (nxt h) (nxt_bij h) _ _ (fun i => ?_)
  have : prv h (nxt h i) = i := nxt_inj h (nxt_prv h _)
  rw [this]

lemma two_obj (h : Feasible p v) :
    ∑ i, (p.c i (nxt h i) + p.c (prv h i) i) = 2 * obj p v := by
  rw [Finset.sum_add_distrib, ← obj_eq h, ← obj_eq' h]; ring

end Global

section Local

variable {p : Params} {v : Vars p}

lemma dl1 (h : Feasible p v) {i j : Fin p.n} (hi : i ≠ depot p) (hj : j ≠ depot p) :
    v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j + ((p.n : ℤ) - 3) * v.x j i ≤ (p.n : ℤ) - 2 := by
  have a1 := h.hu_lo i hi
  have a2 := h.hu_hi i hi
  have b1 := h.hu_lo j hj
  have b2 := h.hu_hi j hj
  rw [x_eq h i j, x_eq h j i]
  split_ifs with e1 e2 e2
  · exfalso; exact no2 h i (by rw [← e1, ← e2])
  · have := u_nxt h (show nxt h i ≠ depot p by rw [← e1]; exact hj)
    rw [← e1] at this; omega
  · have := u_nxt h (show nxt h j ≠ depot p by rw [← e2]; exact hi)
    rw [← e2] at this; omega
  · omega

lemma tri (h : Feasible p v) {a b d : Fin p.n} (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) : v.x a b + v.x b a + v.x a d + v.x d a + v.x b d + v.x d b ≤ 2 := by
  have hc : ({a, b, d} : Finset (Fin p.n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, had]),
      Finset.card_pair hbd]
  have := dfj h {a, b, d} ⟨a, by simp⟩ (by rw [hc]; have := p.hn; omega)
  rw [hc] at this
  simp [Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton, hab, had, hbd,
    Ne.symm hab, Ne.symm had, Ne.symm hbd] at this
  linarith

end Local

section Tour

variable {p : Params} {v : Vars p}

lemma u_hall (h : Feasible p v) : ∀ t : ℕ, t < p.n → ∃ a, v.u a = (t : ℤ) + 1 := by
  intro t
  induction t with
  | zero => intro _; exact ⟨depot p, by rw [h.hu_depot]; simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨a, hua⟩ := ih (by omega)
    have hna : nxt h a ≠ depot p := by
      intro e; have := u_last h e; omega
    refine ⟨nxt h a, ?_⟩
    rw [u_nxt h hna, hua]; push_cast; ring

lemma x_one (h : Feasible p v) {i j : Fin p.n} (e : nxt h i = j) : v.x i j = 1 := by
  rw [x_eq h]; simp [e]

lemma x_zero (h : Feasible p v) {i j : Fin p.n} (e : nxt h i ≠ j) : v.x i j = 0 := by
  rw [x_eq h]; simp [Ne.symm e]

lemma two_cyc (h : Feasible p v) (i j : Fin p.n) : v.x i j + v.x j i ≤ 1 := by
  by_cases h1 : nxt h i = j
  · have hn2 : nxt h j ≠ i := by rw [← h1]; exact no2 h i
    rw [x_one h h1, x_zero h hn2]; norm_num
  · rw [x_zero h h1]
    rcases h.hx_bin j i with e | e <;> rw [e] <;> norm_num

lemma dl_cut (h : Feasible p v) (i j : Fin p.n) (hi : i ≠ depot p) (hj : j ≠ depot p) :
    v.u i - v.u j + ((p.n : ℤ) - 1) * v.x i j + ((p.n : ℤ) - 3) * v.x j i ≤ (p.n : ℤ) - 2 := by
  have hn := p.hn
  have hi1 := h.hu_lo i hi
  have hi2 := h.hu_hi i hi
  have hj1 := h.hu_lo j hj
  have hj2 := h.hu_hi j hj
  by_cases h1 : nxt h i = j
  · have hn2 : nxt h j ≠ i := by rw [← h1]; exact no2 h i
    have hu : v.u j = v.u i + 1 := by rw [← h1]; exact u_nxt h (by rw [h1]; exact hj)
    rw [x_one h h1, x_zero h hn2]
    omega
  · by_cases h2 : nxt h j = i
    · have hu : v.u i = v.u j + 1 := by rw [← h2]; exact u_nxt h (by rw [h2]; exact hi)
      rw [x_one h h2, x_zero h h1]
      omega
    · rw [x_zero h h1, x_zero h h2]
      omega

lemma depot_cuts (h : Feasible p v) (i : Fin p.n) (hi : i ≠ depot p) :
    (v.u i ≥ 3 - v.x (depot p) i + ((p.n : ℤ) - 3) * v.x i (depot p)) ∧
    (v.u i ≤ (p.n : ℤ) - 1 + v.x i (depot p) - ((p.n : ℤ) - 3) * v.x (depot p) i) := by
  have hn := p.hn
  have hD2 : v.u (nxt h (depot p)) = 2 := by
    have := u_nxt h (i := depot p) (nxt_ne h _)
    rw [h.hu_depot] at this; omega
  have hlo := h.hu_lo i hi
  have hhi := h.hu_hi i hi
  have f1 : i = nxt h (depot p) → v.u i = 2 := fun e => by rw [e]; exact hD2
  have f2 : nxt h i = depot p → v.u i = p.n := fun e => u_last h e
  have f3 : nxt h i ≠ depot p → v.u (nxt h i) = v.u i + 1 ∧ v.u (nxt h i) ≤ p.n :=
    fun e => ⟨u_nxt h e, h.hu_hi _ e⟩
  have f4 : i ≠ nxt h (depot p) → 3 ≤ v.u i := by
    intro e
    obtain ⟨q, hqk⟩ := (nxt_bij h).2 i
    have hq : q ≠ depot p := by
      intro e2
      apply e
      rw [e2] at hqk
      exact hqk.symm
    have := u_nxt h (i := q) (by rw [hqk]; exact hi)
    rw [hqk] at this
    have := h.hu_lo _ hq
    omega
  by_cases h1 : i = nxt h (depot p) <;> by_cases h2 : nxt h i = depot p
  · exfalso
    have := f1 h1
    have := f2 h2
    omega
  · rw [x_one h h1.symm, x_zero h h2]
    have := f1 h1
    have := f3 h2
    omega
  · rw [x_zero h (fun e => h1 e.symm), x_one h h2]
    have := f2 h2
    have := f4 h1
    omega
  · rw [x_zero h (fun e => h1 e.symm), x_zero h h2]
    have := f3 h2
    have := f4 h1
    omega

lemma sum_u (h : Feasible p v) : ∑ i, v.u i = ((p.n * (p.n + 1) / 2 : ℕ) : ℤ) := by
  have hn := p.hn
  set f : Fin p.n → ℕ := fun i => (v.u i - 1).toNat with hf
  have hge : ∀ i, 1 ≤ v.u i := by
    intro i
    by_cases hi : i = depot p
    · rw [hi, h.hu_depot]
    · have := h.hu_lo i hi; omega
  have hlt : ∀ i, f i < p.n := by
    intro i
    simp only [hf]
    by_cases hi : i = depot p
    · rw [hi, h.hu_depot]; simp; omega
    · have := h.hu_hi i hi; have := h.hu_lo i hi; omega
  have himg : (univ : Finset (Fin p.n)).image f = range p.n := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact hlt i
    · intro ht
      obtain ⟨a, ha⟩ := u_hall h t ht
      exact ⟨a, by simp only [hf, ha]; omega⟩
  have hinj : Set.InjOn f (univ : Finset (Fin p.n)) := by
    refine Finset.card_image_iff.1 ?_
    rw [himg]; simp
  have hu : ∀ i, v.u i = (f i : ℤ) + 1 := by
    intro i; have := hge i; simp only [hf]; omega
  have key : ∀ m : ℕ, 2 * ∑ t ∈ range m, ((t : ℤ) + 1) = (m : ℤ) * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hdiv : (p.n * (p.n + 1) / 2) * 2 = p.n * (p.n + 1) :=
    Nat.div_mul_cancel (even_iff_two_dvd.1 (Nat.even_mul_succ_self p.n))
  have hdiv' : (((p.n * (p.n + 1) / 2 : ℕ) : ℤ)) * 2 = (p.n : ℤ) * (p.n + 1) := by
    exact_mod_cast hdiv
  have hs : ∑ i, v.u i = ∑ t ∈ range p.n, ((t : ℤ) + 1) := by
    calc ∑ i, v.u i = ∑ i, ((f i : ℤ) + 1) := Finset.sum_congr rfl (fun i _ => hu i)
      _ = ∑ t ∈ (univ : Finset (Fin p.n)).image f, ((t : ℤ) + 1) :=
          (Finset.sum_image (g := f) (f := fun t : ℕ => ((t : ℤ) + 1))
            (fun a ha b hb e => hinj ha hb e)).symm
      _ = ∑ t ∈ range p.n, ((t : ℤ) + 1) := by rw [himg]
  have := key p.n
  linarith

end Tour

end EvoCut.Tsp.CutProof
