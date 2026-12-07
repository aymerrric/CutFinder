/- LIBRARY LABELS
name:       jssp_qwen3-coder-30b_faisan_20261110_075429_sonnet_agent
claim:      valid
problem:    jssp
python:     jssp_qwen3-coder-30b_faisan_20261110_075429_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut strengthens the hybrid approach by enhancing the machine capacity constraints with additional temporal relationships that exploit the disjunctive structure more effectively. While the parent cut already ensures makespan is at least the total processing time per machine, this improvement adds tighter bounds by leveraging the fact that operations on each machine must be scheduled sequential...
families:   machine load bound; operation completion bound
labels:     machine capacity (total processing time on a machine <= makespan); per-operation makespan bounds (start + processing <= Cmax); disjunctive machine-sequencing lower bound on Cmax; operation completion bound for operations on shared machines
techniques: backward induction on machine index along a job: the last operation ends by Cmax and job precedence propagates this to every operation; every operation's completion time S + p is at most Cmax; two distinct operations on the same machine are ordered via a pair of the ordered-pair index with big-M disjunctive constraints; a binary y equal to 0 or 1 selects one of two disjunctive inequalities after substitution; case split on job index and operation index to orient the pair (j1<j2 or same job with k1<k2); induction on set cardinality picking the operation with maximal start time to bound the sum of durations by C - B; pairwise non-overlapping intervals within [0, Cmax] have total length at most Cmax; positive processing times and nonnegative starts and Cmax give the base case and the exchange of the last operation
summary:    The cut states that for each nonempty machine the sum of processing times of its operations is at most Cmax, and that every operation's end time S+p is at most Cmax (in the card>=2 and ordered-pair cases). The proof first shows by backward induction on the operation index within a job that each operation ends by Cmax, then derives pairwise disjointness of same-machine operations from the binary disjunctive variables, and finally proves by induction on set size (removing the operation with the latest start) that disjoint intervals in [0, Cmax] have total duration at most Cmax.
lines:      176 (proof part 153)
prover:     sonnet agent   source: jssp_qwen3-coder-30b_faisan_20261110_075429_sonnet_agent   added: 2026-12-04
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma end_le_Cmax {p : Params} {v : Vars p}
  lemma disjoint_of_same_machine {p : Params} {v : Vars p}
  lemma sum_le_of_pairwise {ι : Type*} [DecidableEq ι]
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Jssp

open BigOperators Finset

namespace EvoCut.Jssp.CutProof

open Classical in
/-- The operations (j, k) assigned to machine r, as in the Python `machine_ops`. -/
noncomputable def machineOps (p : Params) (r : Fin p.nM) : Finset (Fin p.nJ × Fin p.nM) :=
  Finset.univ.filter (fun jk : Fin p.nJ × Fin p.nM => p.machines jk.1 jk.2 = r)

/-- The cut: machine capacity, per-operation makespan bounds, and bounds for non-first operations on a machine. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ r : Fin p.nM, (machineOps p r).Nonempty →
      (∑ jk ∈ machineOps p r, p.times jk.1 jk.2) ≤ v.Cmax) ∧
  (∀ r : Fin p.nM, 2 ≤ (machineOps p r).card →
      ∀ jk ∈ machineOps p r, v.S jk.1 jk.2 + p.times jk.1 jk.2 ≤ v.Cmax) ∧
  (∀ r : Fin p.nM, ∀ j1 : Fin p.nJ, ∀ k1 : Fin p.nM, ∀ j2 : Fin p.nJ, ∀ k2 : Fin p.nM,
      (j1, k1) ∈ machineOps p r → (j2, k2) ∈ machineOps p r →
      (j1 < j2 ∨ (j1 = j2 ∧ k1 < k2)) →
      v.S j2 k2 + p.times j2 k2 ≤ v.Cmax)

private lemma end_le_Cmax {p : Params} {v : Vars p}
    (h : Feasible p v) (j : Fin p.nJ) (k : Fin p.nM) :
    v.S j k + p.times j k ≤ v.Cmax := by
  have key : ∀ (d : ℕ) (k : Fin p.nM),
      p.nM - 1 - k.val = d → v.S j k + p.times j k ≤ v.Cmax := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hlt_k : k.val < p.nM := k.2
      have hnM := p.hnM
      have hkval : k.val = p.nM - 1 := by omega
      have hk_eq : k = last p := by
        apply Fin.ext
        show k.val = p.nM - 1
        exact hkval
      rw [hk_eq]
      exact h.hmakespan j
    | succ d ih =>
      intro k hk
      have hlt_k : k.val < p.nM := k.2
      have hnM := p.hnM
      have hlt : k.val + 1 < p.nM := by omega
      have hk'eq : p.nM - 1 - (⟨k.val + 1, hlt⟩ : Fin p.nM).val = d := by
        show p.nM - 1 - (k.val + 1) = d
        omega
      have hprec := h.hprec j k hlt
      have hIH := ih ⟨k.val + 1, hlt⟩ hk'eq
      have hpos : 0 ≤ p.times j ⟨k.val + 1, hlt⟩ :=
        le_of_lt (p.htimes_pos j ⟨k.val + 1, hlt⟩)
      linarith
  exact key _ k rfl

private lemma disjoint_of_same_machine {p : Params} {v : Vars p}
    (h : Feasible p v) (j1 : Fin p.nJ) (k1 : Fin p.nM)
    (j2 : Fin p.nJ) (k2 : Fin p.nM)
    (hm : p.machines j1 k1 = p.machines j2 k2) (hne : (j1, k1) ≠ (j2, k2)) :
    v.S j1 k1 + p.times j1 k1 ≤ v.S j2 k2 ∨
      v.S j2 k2 + p.times j2 k2 ≤ v.S j1 k1 := by
  have hPair_or : Pair p j1 k1 j2 k2 ∨ Pair p j2 k2 j1 k1 := by
    unfold Pair
    by_cases hj : j1 = j2
    · have hk : k1 ≠ k2 := by
        intro e
        apply hne
        simp [hj, e]
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · left
        exact ⟨Or.inr ⟨hj, hlt⟩, hm⟩
      · right
        exact ⟨Or.inr ⟨hj.symm, hgt⟩, hm.symm⟩
    · rcases lt_or_gt_of_ne hj with hlt | hgt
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

private lemma sum_le_of_pairwise {ι : Type*} [DecidableEq ι]
    (s d : ι → ℝ) (hd : ∀ i, 0 < d i) (n : ℕ) :
    ∀ (T : Finset ι), T.card ≤ n → ∀ (B C : ℝ), B ≤ C →
    (∀ i ∈ T, B ≤ s i) → (∀ i ∈ T, s i + d i ≤ C) →
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → s i + d i ≤ s j ∨ s j + d j ≤ s i) →
    ∑ i ∈ T, d i ≤ C - B := by
  induction n with
  | zero =>
    intro T hcard B C hBC hs he hdisj
    have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    rw [hTe]
    simp only [Finset.sum_empty]
    linarith
  | succ n ih =>
    intro T hcard B C hBC hs he hdisj
    by_cases hT : T.Nonempty
    · obtain ⟨b, hbT, hbmax⟩ := Finset.exists_max_image T s hT
      have hbB : B ≤ s b := hs b hbT
      have hcard_erase : (T.erase b).card ≤ n := by
        have hce := Finset.card_erase_of_mem hbT
        omega
      have he_rest : ∀ i ∈ T.erase b, s i + d i ≤ s b := by
        intro i hi
        have hiT : i ∈ T := Finset.mem_of_mem_erase hi
        have hne : i ≠ b := (Finset.mem_erase.mp hi).1
        have hmax : s i ≤ s b := hbmax i hiT
        rcases hdisj i hiT b hbT hne with hle | hle
        · exact hle
        · exfalso
          have hdb : 0 < d b := hd b
          linarith
      have hIH := ih (T.erase b) hcard_erase B (s b) hbB
        (fun i hi => hs i (Finset.mem_of_mem_erase hi)) he_rest
        (fun i hi j hj hne => hdisj i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hne)
      have hsum : ∑ i ∈ T, d i = d b + ∑ i ∈ T.erase b, d i :=
        (Finset.add_sum_erase _ _ hbT).symm
      have hbC : s b + d b ≤ C := he b hbT
      rw [hsum]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      simp only [Finset.sum_empty]
      linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hF : Feasible p v := h
  have hd_pos : ∀ x : Fin p.nJ × Fin p.nM, 0 < p.times x.1 x.2 :=
    fun x => p.htimes_pos x.1 x.2
  refine ⟨?_, ?_, ?_⟩
  · intro r _
    have hdisj : ∀ x ∈ machineOps p r, ∀ y ∈ machineOps p r, x ≠ y →
        v.S x.1 x.2 + p.times x.1 x.2 ≤ v.S y.1 y.2 ∨
        v.S y.1 y.2 + p.times y.1 y.2 ≤ v.S x.1 x.2 := by
      intro i hi j hj hne
      have hiT : p.machines i.1 i.2 = r := by
        unfold machineOps at hi; simpa using hi
      have hjT : p.machines j.1 j.2 = r := by
        unfold machineOps at hj; simpa using hj
      have hm : p.machines i.1 i.2 = p.machines j.1 j.2 := by rw [hiT, hjT]
      have hne' : (i.1, i.2) ≠ (j.1, j.2) := by simpa using hne
      exact disjoint_of_same_machine hF i.1 i.2 j.1 j.2 hm hne'
    have hbound := sum_le_of_pairwise
      (fun x : Fin p.nJ × Fin p.nM => v.S x.1 x.2)
      (fun x : Fin p.nJ × Fin p.nM => p.times x.1 x.2)
      hd_pos (machineOps p r).card (machineOps p r) le_rfl 0 v.Cmax hF.hCmax_nn
      (fun x _ => hF.hS_nn x.1 x.2) (fun x _ => end_le_Cmax hF x.1 x.2) hdisj
    simpa using hbound
  · intro r _ jk _
    exact end_le_Cmax hF jk.1 jk.2
  · intro r j1 k1 j2 k2 _ _ _
    exact end_le_Cmax hF j2 k2

end EvoCut.Jssp.CutProof
