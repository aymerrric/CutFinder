/- LIBRARY LABELS
name:       jssp_muse-spark-1.3-contributor-recall_kamiche_20261123_154250_sonnet_agent
claim:      valid
problem:    jssp
python:     jssp_muse-spark-1.3-contributor-recall_kamiche_20261123_154250_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The single-machine relaxation with heads and tails. For operation (j,k) let head r=sum_{t<k}p and tail q=sum_{t>k}p, so S>=r and Cmax>=S+p+q in any feasible schedule. On a fixed machine, for any subset S of its operations let r_min=min_S r and q_min=min_S q; sequencing them without overlap from >=r_min gives last completion on the machine >=r_min+sum_S p, and the job of that last operation still n...
families:   head + load + tail bound; machine load bound
labels:     head-tail machine lower bound; one-machine relaxation bound with heads and tails (Jackson preemptive / Carlier-style); threshold-load makespan bound; disjunctive machine capacity bound
techniques: start time of an operation is at least its head, by induction on job position using precedence constraints; start plus processing time plus tail is at most Cmax, by backward induction along the job; binary disjunctive variable equal to 0 or 1 gives one of two precedence orders for operations on the same machine; case split on job index then operation index to get disjunction for any two distinct operations on one machine; pairwise disjoint positive-length intervals inside [a,b] have total length at most b-a, by induction removing the interval with the largest start; operations with head >= r and tail >= q fit in window [r, Cmax - q]; Cmax is nonnegative from feasibility; filter over positions splits as insert of next index, to unfold head and tail sums
summary:    For each machine and any pair of operations o1, o2, the cut states that the head of o1 plus the total processing time of machine operations with head at least that of o1 and tail at least that of o2, plus the tail of o2, is at most Cmax. The proof shows each such operation starts after its head and finishes before Cmax minus its tail (by induction along the job), so these operations form pairwise disjoint intervals (from the disjunctive constraints) inside [head(o1), Cmax - tail(o2)], and an interval-packing induction bounds their total length by the window width.
lines:      203 (proof part 172)
prover:     sonnet agent   source: jssp_muse-spark-1.3-contributor-recall_kamiche_20261123_154250_sonnet_agent   added: 2026-11-30
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma filter_lt_succ {m : ℕ} (k : Fin m) (hk : k.val + 1 < m)
  lemma filter_gt_succ {m : ℕ} (k : Fin m) (hk : k.val + 1 < m)
  lemma head_le_S (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ)
  lemma S_tail_le (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ)
  lemma S_tail_le' (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ)
  lemma head_le_S' (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ)
  lemma intervals {ι : Type*} [DecidableEq ι] (s len : ι → ℝ) (hlen : ∀ i, 0 < len i)
  lemma disj (p : Params) (v : Vars p) (hf : Feasible p v) (j1 : Fin p.nJ) (k1 : Fin p.nM)
  lemma disj_ops (p : Params) (v : Vars p) (hf : Feasible p v) (o o' : Fin p.nJ × Fin p.nM)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Jssp

open BigOperators Finset

namespace EvoCut.Jssp.CutProof

/-- Head of operation `o`: sum of the processing times of the earlier operations of its job. -/
noncomputable def headR (p : Params) (o : Fin p.nJ × Fin p.nM) : ℝ :=
  ∑ t : Fin p.nM with t.val < o.2.val, p.times o.1 t

/-- Tail of operation `o`: sum of the processing times of the later operations of its job. -/
noncomputable def tailQ (p : Params) (o : Fin p.nJ × Fin p.nM) : ℝ :=
  ∑ t : Fin p.nM with o.2.val < t.val, p.times o.1 t

/-- Operations (j, k) that run on machine `mm`. -/
noncomputable def machOps (p : Params) (mm : Fin p.nM) : Finset (Fin p.nJ × Fin p.nM) :=
  Finset.univ.filter (fun o => p.machines o.1 o.2 = mm)

/-- Total processing time of the operations on `mm` with head ≥ rv and tail ≥ qv. -/
noncomputable def thresholdLoad (p : Params) (mm : Fin p.nM) (rv qv : ℝ) : ℝ :=
  ∑ o ∈ (machOps p mm).filter (fun o => rv ≤ headR p o ∧ qv ≤ tailQ p o), p.times o.1 o.2

/-- Per machine with operations: `Cmax ≥ best`, where `best` starts at 0 and is the max of rv+s+qv over positive-load thresholds. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ mm : Fin p.nM, (machOps p mm).Nonempty →
    0 ≤ v.Cmax ∧
    ∀ o1 ∈ machOps p mm, ∀ o2 ∈ machOps p mm,
      0 < thresholdLoad p mm (headR p o1) (tailQ p o2) →
      headR p o1 + thresholdLoad p mm (headR p o1) (tailQ p o2) + tailQ p o2 ≤ v.Cmax

private lemma filter_lt_succ {m : ℕ} (k : Fin m) (hk : k.val + 1 < m) :
    (univ.filter (fun t : Fin m => t.val < k.val + 1))
      = insert k (univ.filter (fun t : Fin m => t.val < k.val)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma filter_gt_succ {m : ℕ} (k : Fin m) (hk : k.val + 1 < m) :
    (univ.filter (fun t : Fin m => k.val < t.val))
      = insert (⟨k.val + 1, hk⟩ : Fin m)
          (univ.filter (fun t : Fin m => k.val + 1 < t.val)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

/-- The start of an operation is after its head. -/
private lemma head_le_S (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ) :
    ∀ (n : ℕ) (hn : n < p.nM), headR p (j, ⟨n, hn⟩) ≤ v.S j ⟨n, hn⟩ := by
  intro n
  induction n with
  | zero =>
    intro hn
    have h0 : (univ.filter (fun t : Fin p.nM => t.val < 0)) = ∅ := by
      ext t
      simp
    unfold headR
    simp only [h0, Finset.sum_empty]
    exact hf.hS_nn j _
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    have hpr := hf.hprec j ⟨n, by omega⟩ hn
    unfold headR at ih' ⊢
    simp only at ih' ⊢
    rw [filter_lt_succ (⟨n, by omega⟩ : Fin p.nM) hn, Finset.sum_insert (by simp)]
    simp only at ih' ⊢
    linarith

/-- The end of an operation plus its tail is before the makespan. -/
private lemma S_tail_le (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ) :
    ∀ (d : ℕ) (k : Fin p.nM), k.val + d = p.nM - 1 →
      v.S j k + p.times j k + tailQ p (j, k) ≤ v.Cmax := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hkl : k = last p := by
      apply Fin.ext
      simp only [last]
      omega
    have h0 : (univ.filter (fun t : Fin p.nM => k.val < t.val)) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt]
      have := t.isLt
      omega
    unfold tailQ
    simp only [h0, Finset.sum_empty]
    rw [hkl]
    have := hf.hmakespan j
    linarith
  | succ d ih =>
    intro k hk
    have hk1 : k.val + 1 < p.nM := by omega
    have ih' := ih ⟨k.val + 1, hk1⟩ (by simp only; omega)
    have hpr := hf.hprec j k hk1
    unfold tailQ at ih' ⊢
    simp only at ih' ⊢
    rw [filter_gt_succ k hk1, Finset.sum_insert (by simp)]
    linarith

private lemma S_tail_le' (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ)
    (k : Fin p.nM) : v.S j k + p.times j k + tailQ p (j, k) ≤ v.Cmax :=
  S_tail_le p v hf j (p.nM - 1 - k.val) k (by have := k.isLt; omega)

private lemma head_le_S' (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ)
    (k : Fin p.nM) : headR p (j, k) ≤ v.S j k :=
  head_le_S p v hf j k.val k.isLt

/-- Pairwise disjoint intervals of positive length inside `[a, b]` have total length `≤ b - a`. -/
private lemma intervals {ι : Type*} [DecidableEq ι] (s len : ι → ℝ) (hlen : ∀ i, 0 < len i)
    (a : ℝ) : ∀ (n : ℕ) (T : Finset ι), T.card = n → ∀ b : ℝ, a ≤ b →
      (∀ i ∈ T, a ≤ s i ∧ s i + len i ≤ b) →
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → s i + len i ≤ s j ∨ s j + len j ≤ s i) →
      a + ∑ i ∈ T, len i ≤ b := by
  intro n
  induction n with
  | zero =>
    intro T hT b hab _ _
    rw [Finset.card_eq_zero.mp hT]
    simpa using hab
  | succ n ih =>
    intro T hT b hab hin hdis
    have hne : T.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image T s hne
    have hrest := ih (T.erase i) (by rw [Finset.card_erase_of_mem hi]; omega) (s i) (hin i hi).1
      (fun j hj => by
        have hjT := Finset.mem_of_mem_erase hj
        have hji := Finset.ne_of_mem_erase hj
        refine ⟨(hin j hjT).1, ?_⟩
        rcases hdis i hi j hjT (Ne.symm hji) with h | h
        · have := hmax j hjT; have := hlen i; linarith
        · exact h)
      (fun j hj k hk hjk =>
        hdis j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk) hjk)
    rw [← Finset.add_sum_erase T len hi]
    have := (hin i hi).2
    linarith

private lemma disj (p : Params) (v : Vars p) (hf : Feasible p v) (j1 : Fin p.nJ) (k1 : Fin p.nM)
    (j2 : Fin p.nJ) (k2 : Fin p.nM) (h : Pair p j1 k1 j2 k2) :
    v.S j1 k1 + p.times j1 k1 ≤ v.S j2 k2 ∨ v.S j2 k2 + p.times j2 k2 ≤ v.S j1 k1 := by
  rcases hf.hy_bin _ _ _ _ h with hy | hy
  · right
    have := hf.hdisj2 _ _ _ _ h
    rw [hy] at this
    simpa using this
  · left
    have := hf.hdisj1 _ _ _ _ h
    rw [hy] at this
    simpa using this

private lemma disj_ops (p : Params) (v : Vars p) (hf : Feasible p v) (o o' : Fin p.nJ × Fin p.nM)
    (hsame : p.machines o.1 o.2 = p.machines o'.1 o'.2) (hne : o ≠ o') :
    v.S o.1 o.2 + p.times o.1 o.2 ≤ v.S o'.1 o'.2 ∨
      v.S o'.1 o'.2 + p.times o'.1 o'.2 ≤ v.S o.1 o.2 := by
  rcases lt_trichotomy o.1 o'.1 with h | h | h
  · exact disj p v hf _ _ _ _ ⟨Or.inl h, hsame⟩
  · rcases lt_trichotomy o.2 o'.2 with h' | h' | h'
    · exact disj p v hf _ _ _ _ ⟨Or.inr ⟨h, h'⟩, hsame⟩
    · exact absurd (Prod.ext h h') hne
    · exact (disj p v hf _ _ _ _ ⟨Or.inr ⟨h.symm, h'⟩, hsame.symm⟩).symm
  · exact (disj p v hf _ _ _ _ ⟨Or.inl h, hsame.symm⟩).symm

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf
  have hf' : Feasible p v := hf
  intro mm _
  refine ⟨hf'.hCmax_nn, ?_⟩
  intro o1 _ o2 _ hpos
  set T := (machOps p mm).filter (fun o => headR p o1 ≤ headR p o ∧ tailQ p o2 ≤ tailQ p o)
    with hT
  have hload : thresholdLoad p mm (headR p o1) (tailQ p o2) = ∑ o ∈ T, p.times o.1 o.2 := rfl
  have hTne : T.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    rw [hload, hE, Finset.sum_empty] at hpos
    exact lt_irrefl _ hpos
  have hbnd : ∀ o ∈ T, headR p o1 ≤ v.S o.1 o.2 ∧
      v.S o.1 o.2 + p.times o.1 o.2 ≤ v.Cmax - tailQ p o2 := by
    intro o ho
    have h := (Finset.mem_filter.mp ho).2
    have h3 := head_le_S' p v hf' o.1 o.2
    have h4 := S_tail_le' p v hf' o.1 o.2
    constructor <;> linarith [h.1, h.2]
  have hab : headR p o1 ≤ v.Cmax - tailQ p o2 := by
    obtain ⟨o, ho⟩ := hTne
    have h1 := hbnd o ho
    have h2 := p.htimes_pos o.1 o.2
    linarith [h1.1, h1.2]
  have key := intervals (fun o : Fin p.nJ × Fin p.nM => v.S o.1 o.2)
    (fun o : Fin p.nJ × Fin p.nM => p.times o.1 o.2) (fun o => p.htimes_pos o.1 o.2)
    (headR p o1) T.card T rfl (v.Cmax - tailQ p o2) hab hbnd
    (fun o ho o' ho' hne => by
      have hm : p.machines o.1 o.2 = mm := (Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).2
      have hm' : p.machines o'.1 o'.2 = mm :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp ho').1).2
      exact disj_ops p v hf' o o' (by rw [hm, hm']) hne)
  rw [hload]
  linarith

end EvoCut.Jssp.CutProof
