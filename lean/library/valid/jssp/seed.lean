/- LIBRARY LABELS
name:       seed
claim:      valid
problem:    jssp
python:     seed.py   (the cut's Python code and idea, next to this file)
idea:       Machine load bound: a machine processes its operations one at a time, so the schedule lasts at least the sum of the processing times of the operations on that machine: for every machine r, Cmax >= sum of p[j, k] over the operations (j, k) with machines[j][k] == r. Valid for every feasible schedule; the LP relaxation, whose big-M disjunctions are almost free, ignores it.
families:   machine load bound
labels:     machine load lower bound on makespan; single-machine capacity bound; disjunctive machine non-overlap (no-overlap) bound
techniques: every operation finishes by Cmax by chaining job precedences to the last operation (induction on remaining operations); processing times are positive so dropping later operations in a job chain only loosens the bound; two distinct operations on the same machine do not overlap (case split on binary ordering variable y = 0 or 1); big-M disjunctive constraints with y fixed to 0 or 1 reduce to a plain precedence inequality; each same-machine pair is covered by the Pair ordering in one direction or the other, using job index or position order; pairwise disjoint intervals within [0, Cmax] have total length at most Cmax (induction on cardinality, removing the interval with the latest start); start times and Cmax are nonnegative, so all intervals lie in [0, Cmax]; rewrite the double sum over jobs and operations as a filtered sum over pairs (Fintype.sum_prod_type, Finset.sum_filter)
summary:    The cut says Cmax is at least the total processing time of all operations assigned to each machine. The proof shows that operations on one machine form pairwise disjoint intervals inside [0, Cmax], by big-M disjunctive constraints with binary y and precedence chaining to the last operation, then bounds their total length by induction on the set size, removing the latest-starting interval each time.
lines:      217 (proof part 203)
prover:     muse-spark-1.3-contributor loop   source: seed   added: 2026-11-30
lemmas:
  def Cut (p : EvoCut.Jssp.Params) (v : EvoCut.Jssp.Vars p) : Prop
  lemma end_le_Cmax {p : EvoCut.Jssp.Params} {v : EvoCut.Jssp.Vars p}
  lemma disjoint_of_same_machine {p : EvoCut.Jssp.Params} {v : EvoCut.Jssp.Vars p}
  lemma sum_le_of_pairwise {ι : Type*} [DecidableEq ι]
  theorem cut_valid : EvoCut.Jssp.formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Jssp
import Mathlib

open BigOperators Finset

namespace EvoCut.Jssp.CutProof

/-- Total processing time of the operations that require machine `r`. -/
noncomputable def machineLoad (p : EvoCut.Jssp.Params) (r : Fin p.nM) : ℝ :=
  ∑ j : Fin p.nJ, ∑ k : Fin p.nM, if p.machines j k = r then p.times j k else 0

/-- Machine load bound: `Cmax` is at least the load of every machine. -/
def Cut (p : EvoCut.Jssp.Params) (v : EvoCut.Jssp.Vars p) : Prop :=
  ∀ r : Fin p.nM, machineLoad p r ≤ v.Cmax

/-- Every operation ends by `Cmax`, by chaining precedences to the last operation. -/
private lemma end_le_Cmax {p : EvoCut.Jssp.Params} {v : EvoCut.Jssp.Vars p}
    (h : EvoCut.Jssp.Feasible p v) (j : Fin p.nJ) (k : Fin p.nM) :
    v.S j k + p.times j k ≤ v.Cmax := by
  have key : ∀ (d : ℕ) (k : Fin p.nM),
      p.nM - 1 - k.val = d → v.S j k + p.times j k ≤ v.Cmax := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hlt_k : k.val < p.nM := k.2
      have hnM := p.hnM
      have hle : k.val ≤ p.nM - 1 := by omega
      have hkval : k.val = p.nM - 1 := by omega
      have hlast_val : (EvoCut.Jssp.last p).val = p.nM - 1 := rfl
      have hk_eq : k = EvoCut.Jssp.last p := by
        apply Fin.ext
        rw [hlast_val]
        exact hkval
      rw [hk_eq]
      exact h.hmakespan j
    | succ d ih =>
      intro k hk
      have hlt_k : k.val < p.nM := k.2
      have hnM := p.hnM
      have hlt : k.val + 1 < p.nM := by omega
      have hval : (⟨k.val + 1, hlt⟩ : Fin p.nM).val = k.val + 1 := rfl
      have hk'eq : p.nM - 1 - (⟨k.val + 1, hlt⟩ : Fin p.nM).val = d := by
        rw [hval]
        omega
      have hprec := h.hprec j k hlt
      have hIH := ih ⟨k.val + 1, hlt⟩ hk'eq
      have hpos : 0 ≤ p.times j ⟨k.val + 1, hlt⟩ :=
        le_of_lt (p.htimes_pos j ⟨k.val + 1, hlt⟩)
      linarith
  exact key _ k rfl

/-- Two distinct operations on the same machine do not overlap. -/
private lemma disjoint_of_same_machine {p : EvoCut.Jssp.Params} {v : EvoCut.Jssp.Vars p}
    (h : EvoCut.Jssp.Feasible p v) (j1 : Fin p.nJ) (k1 : Fin p.nM)
    (j2 : Fin p.nJ) (k2 : Fin p.nM)
    (hm : p.machines j1 k1 = p.machines j2 k2) (hne : (j1, k1) ≠ (j2, k2)) :
    v.S j1 k1 + p.times j1 k1 ≤ v.S j2 k2 ∨
      v.S j2 k2 + p.times j2 k2 ≤ v.S j1 k1 := by
  have hPair_or :
      EvoCut.Jssp.Pair p j1 k1 j2 k2 ∨ EvoCut.Jssp.Pair p j2 k2 j1 k1 := by
    unfold EvoCut.Jssp.Pair
    by_cases hj : j1 = j2
    · have hk : k1 ≠ k2 := by
        intro e
        apply hne
        have heq : (j1, k1) = (j2, k2) := by simp [hj, e]
        exact heq
      have hkk := lt_or_gt_of_ne hk
      rcases hkk with hlt | hgt
      · left
        exact ⟨Or.inr ⟨hj, hlt⟩, hm⟩
      · right
        exact ⟨Or.inr ⟨hj.symm, hgt⟩, hm.symm⟩
    · have hjj := lt_or_gt_of_ne hj
      rcases hjj with hlt | hgt
      · left
        exact ⟨Or.inl hlt, hm⟩
      · right
        exact ⟨Or.inl hgt, hm.symm⟩
  rcases hPair_or with hP | hP
  · rcases h.hy_bin j1 k1 j2 k2 hP with hy0 | hy1
    · right
      have h2 := h.hdisj2 j1 k1 j2 k2 hP
      have hyR : (v.y j1 k1 j2 k2 : ℝ) = 0 := by rw [hy0]; norm_cast
      rw [hyR, mul_zero, add_zero] at h2
      exact h2
    · left
      have h1 := h.hdisj1 j1 k1 j2 k2 hP
      have hyR : (v.y j1 k1 j2 k2 : ℝ) = 1 := by rw [hy1]; norm_cast
      rw [hyR, sub_self, mul_zero, add_zero] at h1
      exact h1
  · rcases h.hy_bin j2 k2 j1 k1 hP with hy0 | hy1
    · left
      have h2 := h.hdisj2 j2 k2 j1 k1 hP
      have hyR : (v.y j2 k2 j1 k1 : ℝ) = 0 := by rw [hy0]; norm_cast
      rw [hyR, mul_zero, add_zero] at h2
      exact h2
    · right
      have h1 := h.hdisj1 j2 k2 j1 k1 hP
      have hyR : (v.y j2 k2 j1 k1 : ℝ) = 1 := by rw [hy1]; norm_cast
      rw [hyR, sub_self, mul_zero, add_zero] at h1
      exact h1

/-- A finite family of pairwise disjoint intervals in `[B,C]` has total length at most `C-B`. -/
private lemma sum_le_of_pairwise {ι : Type*} [DecidableEq ι]
    (s d : ι → ℝ) (hd : ∀ i, 0 < d i) (n : ℕ) :
    ∀ (T : Finset ι), T.card ≤ n → ∀ (B C : ℝ), B ≤ C →
    (∀ i ∈ T, B ≤ s i) → (∀ i ∈ T, s i + d i ≤ C) →
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → s i + d i ≤ s j ∨ s j + d j ≤ s i) →
    ∑ i ∈ T, d i ≤ C - B := by
  induction n with
  | zero =>
    intro T hcard B C hBC hs he hdisj
    have h0 : T.card = 0 := Nat.le_zero.mp hcard
    have hTe : T = ∅ := Finset.card_eq_zero.mp h0
    rw [hTe]
    simp only [Finset.sum_empty]
    linarith
  | succ n ih =>
    intro T hcard B C hBC hs he hdisj
    by_cases hT : T.Nonempty
    · obtain ⟨b, hbT, hbmax⟩ := Finset.exists_max_image T s hT
      have hbB : B ≤ s b := hs b hbT
      have hbC : s b + d b ≤ C := he b hbT
      have hcard_erase : (T.erase b).card ≤ n := by
        have hce := Finset.card_erase_of_mem hbT
        omega
      have he_rest : ∀ i ∈ T.erase b, s i + d i ≤ s b := by
        intro i hi
        have hiT : i ∈ T := Finset.mem_of_mem_erase hi
        have hne : i ≠ b := (Finset.mem_erase.mp hi).1
        have hmax : s i ≤ s b := hbmax i hiT
        have hdis := hdisj i hiT b hbT hne
        rcases hdis with hle | hle
        · exact hle
        · exfalso
          have hdb : 0 < d b := hd b
          linarith
      have hs_rest : ∀ i ∈ T.erase b, B ≤ s i :=
        fun i hi => hs i (Finset.mem_of_mem_erase hi)
      have hdisj_rest : ∀ i ∈ T.erase b, ∀ j ∈ T.erase b, i ≠ j →
          s i + d i ≤ s j ∨ s j + d j ≤ s i := by
        intro i hi j hj hne
        exact hdisj i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hne
      have hIH := ih (T.erase b) hcard_erase B (s b) hbB hs_rest he_rest hdisj_rest
      have hsum : ∑ i ∈ T, d i = d b + ∑ i ∈ T.erase b, d i :=
        (Finset.add_sum_erase _ _ hbT).symm
      rw [hsum]
      linarith
    · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      rw [hTe]
      simp only [Finset.sum_empty]
      linarith

theorem cut_valid : EvoCut.Jssp.formulation.ValidCut Cut := by
  intro p v h r
  have hF : EvoCut.Jssp.Feasible p v := h
  have hd_pos : ∀ x : Fin p.nJ × Fin p.nM, 0 < p.times x.1 x.2 :=
    fun x => p.htimes_pos x.1 x.2
  have hs_nn : ∀ x ∈ Finset.univ.filter
      (fun x : Fin p.nJ × Fin p.nM => p.machines x.1 x.2 = r),
      (0 : ℝ) ≤ (fun x : Fin p.nJ × Fin p.nM => v.S x.1 x.2) x := by
    intro x _
    exact hF.hS_nn x.1 x.2
  have he_C : ∀ x ∈ Finset.univ.filter
      (fun x : Fin p.nJ × Fin p.nM => p.machines x.1 x.2 = r),
      (fun x : Fin p.nJ × Fin p.nM => v.S x.1 x.2) x +
        (fun x : Fin p.nJ × Fin p.nM => p.times x.1 x.2) x ≤ v.Cmax := by
    intro x _
    exact end_le_Cmax hF x.1 x.2
  have hdisj : ∀ x ∈ Finset.univ.filter
      (fun x : Fin p.nJ × Fin p.nM => p.machines x.1 x.2 = r),
      ∀ y ∈ Finset.univ.filter
        (fun x : Fin p.nJ × Fin p.nM => p.machines x.1 x.2 = r),
      x ≠ y →
      (fun x : Fin p.nJ × Fin p.nM => v.S x.1 x.2) x +
        (fun x : Fin p.nJ × Fin p.nM => p.times x.1 x.2) x ≤
        (fun x : Fin p.nJ × Fin p.nM => v.S x.1 x.2) y ∨
      (fun x : Fin p.nJ × Fin p.nM => v.S x.1 x.2) y +
        (fun x : Fin p.nJ × Fin p.nM => p.times x.1 x.2) y ≤
        (fun x : Fin p.nJ × Fin p.nM => v.S x.1 x.2) x := by
    intro i hi j hj hne
    have hiT : p.machines i.1 i.2 = r := (Finset.mem_filter.mp hi).2
    have hjT : p.machines j.1 j.2 = r := (Finset.mem_filter.mp hj).2
    have hm : p.machines i.1 i.2 = p.machines j.1 j.2 := by rw [hiT, hjT]
    have hne' : (i.1, i.2) ≠ (j.1, j.2) := by
      intro e
      apply hne
      have hi_eq : i = (i.1, i.2) := (Prod.mk.eta).symm
      have hj_eq : j = (j.1, j.2) := (Prod.mk.eta).symm
      rw [hi_eq, hj_eq, e]
    exact disjoint_of_same_machine hF i.1 i.2 j.1 j.2 hm hne'
  have hbound := sum_le_of_pairwise
    (fun x : Fin p.nJ × Fin p.nM => v.S x.1 x.2)
    (fun x : Fin p.nJ × Fin p.nM => p.times x.1 x.2)
    hd_pos
    ((Finset.univ.filter
      (fun x : Fin p.nJ × Fin p.nM => p.machines x.1 x.2 = r)).card)
    (Finset.univ.filter
      (fun x : Fin p.nJ × Fin p.nM => p.machines x.1 x.2 = r))
    (le_refl _) 0 v.Cmax hF.hCmax_nn hs_nn he_C hdisj
  have h1 : machineLoad p r =
      ∑ x : Fin p.nJ × Fin p.nM,
        if p.machines x.1 x.2 = r then p.times x.1 x.2 else 0 := by
    unfold machineLoad
    rw [Fintype.sum_prod_type]
  have h2 : (∑ x : Fin p.nJ × Fin p.nM,
        if p.machines x.1 x.2 = r then p.times x.1 x.2 else 0) =
      ∑ i ∈ Finset.univ.filter
        (fun x : Fin p.nJ × Fin p.nM => p.machines x.1 x.2 = r),
        p.times i.1 i.2 := by
    rw [Finset.sum_filter]
  have hload := h1.trans h2
  rw [hload]
  simpa using hbound
