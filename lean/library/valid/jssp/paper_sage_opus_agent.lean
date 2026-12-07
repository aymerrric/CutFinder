/- LIBRARY LABELS
name:       paper_sage_opus_agent
claim:      valid
problem:    jssp
python:     paper_sage_opus_agent.py   (the cut's Python code and idea, next to this file)
idea:       (see the comments of the code)
families:   average load bound; head + load + tail bound; job length bound
labels:     average machine load bound on makespan; machine critical path bound (load plus minimum head plus minimum tail); longest job bound (job duration lower bound on makespan)
techniques: head of an operation is at most its start time, by induction along the job's routing using precedence constraints; start plus processing time plus tail is at most Cmax, by backward induction along the job's routing; filter set of earlier or later operations splits as insert of the adjacent operation plus remaining filter; disjunctive binary y gives one of two orderings, so operations on the same machine are pairwise non-overlapping; pairwise disjoint positive-length intervals inside [a, b] have total length at most b - a, by induction removing the interval with the latest start; minHead and minTail are lower bounds on the head and tail of every operation on the machine, via csInf_le, and are nonnegative; sum of all processing times equals the sum of machine loads by regrouping with sum_fiberwise and sum_comm; each machine load is at most Cmax, so the average of nM loads is at most Cmax
summary:    The cut states three lower bounds on Cmax: the total processing time divided by the number of machines, load of each machine plus the smallest head and smallest tail on it, and the length of each job. The proof shows head and tail bounds from precedence by induction, packs the disjoint operations of one machine into the window between the minimum head and Cmax minus the minimum tail, and derives the average bound by summing the per-machine load bounds, while the job bound follows from the first operation's start being nonnegative plus its tail.
lines:      265 (proof part 232)
prover:     opus agent   source: paper_sage_opus_agent   added: 2026-11-30
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma head_nonneg (p : Params) (j : Fin p.nJ) (k : Fin p.nM) : 0 ≤ head p j k
  lemma tail_nonneg (p : Params) (j : Fin p.nJ) (k : Fin p.nM) : 0 ≤ tail p j k
  lemma filter_lt_succ {m : ℕ} (k : Fin m) (hk : k.val + 1 < m)
  lemma filter_gt_succ {m : ℕ} (k : Fin m) (hk : k.val + 1 < m)
  lemma head_le_S (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ)
  lemma S_tail_le (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ)
  lemma S_tail_le' (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ)
  lemma head_le_S' (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ)
  lemma intervals {ι : Type*} [DecidableEq ι] (s len : ι → ℝ) (hlen : ∀ i, 0 < len i)
  lemma disj (p : Params) (v : Vars p) (hf : Feasible p v) (j1 : Fin p.nJ) (k1 : Fin p.nM)
  lemma minHead_le (p : Params) (r : Fin p.nM) (j : Fin p.nJ) (k : Fin p.nM)
  lemma minTail_le (p : Params) (r : Fin p.nM) (j : Fin p.nJ) (k : Fin p.nM)
  lemma minHead_nonneg (p : Params) (r : Fin p.nM) : 0 ≤ minHead p r
  lemma minTail_nonneg (p : Params) (r : Fin p.nM) : 0 ≤ minTail p r
  lemma machine_path (p : Params) (v : Vars p) (hf : Feasible p v) (r : Fin p.nM)
  lemma job_le (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Jssp

open BigOperators Finset

namespace EvoCut.Jssp.CutProof

/-- Head of operation (j, k): total time of the operations of job j before k. -/
noncomputable def head (p : Params) (j : Fin p.nJ) (k : Fin p.nM) : ℝ :=
  ∑ t ∈ (univ.filter (fun t : Fin p.nM => t < k)), p.times j t

/-- Tail of operation (j, k): total time of the operations of job j after k. -/
noncomputable def tail (p : Params) (j : Fin p.nJ) (k : Fin p.nM) : ℝ :=
  ∑ t ∈ (univ.filter (fun t : Fin p.nM => k < t)), p.times j t

/-- Load of machine r: total time of the operations that run on r. -/
noncomputable def load (p : Params) (r : Fin p.nM) : ℝ :=
  ∑ j : Fin p.nJ, ∑ k ∈ (univ.filter (fun k : Fin p.nM => p.machines j k = r)), p.times j k

/-- Smallest head among the operations on machine r (the Python `min`). -/
noncomputable def minHead (p : Params) (r : Fin p.nM) : ℝ :=
  sInf {x : ℝ | ∃ (j : Fin p.nJ) (k : Fin p.nM), p.machines j k = r ∧ x = head p j k}

/-- Smallest tail among the operations on machine r (the Python `min`). -/
noncomputable def minTail (p : Params) (r : Fin p.nM) : ℝ :=
  sInf {x : ℝ | ∃ (j : Fin p.nJ) (k : Fin p.nM), p.machines j k = r ∧ x = tail p j k}

/-- SAGE-JSSP cuts: average machine load, machine critical path, and longest job. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (v.Cmax ≥ (∑ j : Fin p.nJ, ∑ k : Fin p.nM, p.times j k) / (p.nM : ℝ)) ∧
  (∀ r : Fin p.nM, v.Cmax ≥ load p r + minHead p r + minTail p r) ∧
  (∀ j : Fin p.nJ, v.Cmax ≥ ∑ k : Fin p.nM, p.times j k)

private lemma head_nonneg (p : Params) (j : Fin p.nJ) (k : Fin p.nM) : 0 ≤ head p j k :=
  Finset.sum_nonneg (fun t _ => le_of_lt (p.htimes_pos j t))

private lemma tail_nonneg (p : Params) (j : Fin p.nJ) (k : Fin p.nM) : 0 ≤ tail p j k :=
  Finset.sum_nonneg (fun t _ => le_of_lt (p.htimes_pos j t))

private lemma filter_lt_succ {m : ℕ} (k : Fin m) (hk : k.val + 1 < m) :
    (univ.filter (fun t : Fin m => t < (⟨k.val + 1, hk⟩ : Fin m)))
      = insert k (univ.filter (fun t : Fin m => t < k)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.lt_def, Fin.ext_iff]
  omega

private lemma filter_gt_succ {m : ℕ} (k : Fin m) (hk : k.val + 1 < m) :
    (univ.filter (fun t : Fin m => k < t))
      = insert (⟨k.val + 1, hk⟩ : Fin m)
          (univ.filter (fun t : Fin m => (⟨k.val + 1, hk⟩ : Fin m) < t)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.lt_def, Fin.ext_iff]
  omega

/-- The start of an operation is after its head. -/
private lemma head_le_S (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ) :
    ∀ (n : ℕ) (hn : n < p.nM), head p j ⟨n, hn⟩ ≤ v.S j ⟨n, hn⟩ := by
  intro n
  induction n with
  | zero =>
    intro hn
    have h0 : (univ.filter (fun t : Fin p.nM => t < (⟨0, hn⟩ : Fin p.nM))) = ∅ := by
      ext t
      simp [Fin.lt_def]
    unfold head
    rw [h0, Finset.sum_empty]
    exact hf.hS_nn j _
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    have hpr := hf.hprec j ⟨n, by omega⟩ hn
    unfold head at ih' ⊢
    rw [filter_lt_succ (⟨n, by omega⟩ : Fin p.nM) hn, Finset.sum_insert (by simp)]
    linarith

/-- The end of an operation plus its tail is before the makespan. -/
private lemma S_tail_le (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ) :
    ∀ (d : ℕ) (k : Fin p.nM), k.val + d = p.nM - 1 →
      v.S j k + p.times j k + tail p j k ≤ v.Cmax := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hkl : k = last p := by
      apply Fin.ext
      simp only [last]
      omega
    have h0 : (univ.filter (fun t : Fin p.nM => k < t)) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        Fin.lt_def, not_lt]
      omega
    unfold tail
    rw [h0, Finset.sum_empty, hkl]
    have := hf.hmakespan j
    linarith
  | succ d ih =>
    intro k hk
    have hk1 : k.val + 1 < p.nM := by omega
    have ih' := ih ⟨k.val + 1, hk1⟩ (by simp only; omega)
    have hpr := hf.hprec j k hk1
    unfold tail at ih' ⊢
    rw [filter_gt_succ k hk1, Finset.sum_insert (by simp [Fin.lt_def])]
    linarith

private lemma S_tail_le' (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ)
    (k : Fin p.nM) : v.S j k + p.times j k + tail p j k ≤ v.Cmax :=
  S_tail_le p v hf j (p.nM - 1 - k.val) k (by have := k.isLt; omega)

private lemma head_le_S' (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ)
    (k : Fin p.nM) : head p j k ≤ v.S j k :=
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

private lemma minHead_le (p : Params) (r : Fin p.nM) (j : Fin p.nJ) (k : Fin p.nM)
    (h : p.machines j k = r) : minHead p r ≤ head p j k :=
  csInf_le ⟨0, by rintro x ⟨j', k', _, rfl⟩; exact head_nonneg p j' k'⟩ ⟨j, k, h, rfl⟩

private lemma minTail_le (p : Params) (r : Fin p.nM) (j : Fin p.nJ) (k : Fin p.nM)
    (h : p.machines j k = r) : minTail p r ≤ tail p j k :=
  csInf_le ⟨0, by rintro x ⟨j', k', _, rfl⟩; exact tail_nonneg p j' k'⟩ ⟨j, k, h, rfl⟩

private lemma minHead_nonneg (p : Params) (r : Fin p.nM) : 0 ≤ minHead p r :=
  Real.sInf_nonneg (by rintro x ⟨j, k, _, rfl⟩; exact head_nonneg p j k)

private lemma minTail_nonneg (p : Params) (r : Fin p.nM) : 0 ≤ minTail p r :=
  Real.sInf_nonneg (by rintro x ⟨j, k, _, rfl⟩; exact tail_nonneg p j k)

private lemma machine_path (p : Params) (v : Vars p) (hf : Feasible p v) (r : Fin p.nM) :
    load p r + minHead p r + minTail p r ≤ v.Cmax := by
  set T : Finset (Fin p.nJ × Fin p.nM) :=
    univ.filter (fun o : Fin p.nJ × Fin p.nM => p.machines o.1 o.2 = r) with hTdef
  have hload : load p r = ∑ o ∈ T, p.times o.1 o.2 := by
    simp only [load, hTdef, Finset.sum_filter, Fintype.sum_prod_type]
  have hab : minHead p r ≤ v.Cmax - minTail p r := by
    by_cases hex : ∃ j k, p.machines j k = r
    · obtain ⟨j, k, h⟩ := hex
      have h1 := minHead_le p r j k h
      have h2 := minTail_le p r j k h
      have h3 := head_le_S' p v hf j k
      have h4 := S_tail_le' p v hf j k
      have h5 := p.htimes_pos j k
      linarith
    · have e1 : {x : ℝ | ∃ (j : Fin p.nJ) (k : Fin p.nM), p.machines j k = r ∧ x = head p j k}
          = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨j, k, h, _⟩
        exact hex ⟨j, k, h⟩
      have e2 : {x : ℝ | ∃ (j : Fin p.nJ) (k : Fin p.nM), p.machines j k = r ∧ x = tail p j k}
          = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨j, k, h, _⟩
        exact hex ⟨j, k, h⟩
      unfold minHead minTail
      rw [e1, e2, Real.sInf_empty]
      have := hf.hCmax_nn
      linarith
  have key := intervals (fun o : Fin p.nJ × Fin p.nM => v.S o.1 o.2)
    (fun o : Fin p.nJ × Fin p.nM => p.times o.1 o.2) (fun o => p.htimes_pos o.1 o.2)
    (minHead p r) T.card T rfl (v.Cmax - minTail p r) hab
    (fun o ho => by
      have hm : p.machines o.1 o.2 = r := (Finset.mem_filter.mp ho).2
      have h1 := minHead_le p r o.1 o.2 hm
      have h2 := minTail_le p r o.1 o.2 hm
      have h3 := head_le_S' p v hf o.1 o.2
      have h4 := S_tail_le' p v hf o.1 o.2
      constructor <;> linarith)
    (fun o ho o' ho' hne => by
      have hm : p.machines o.1 o.2 = r := (Finset.mem_filter.mp ho).2
      have hm' : p.machines o'.1 o'.2 = r := (Finset.mem_filter.mp ho').2
      have hsame : p.machines o.1 o.2 = p.machines o'.1 o'.2 := by rw [hm, hm']
      rcases lt_trichotomy o.1 o'.1 with h | h | h
      · exact disj p v hf _ _ _ _ ⟨Or.inl h, hsame⟩
      · rcases lt_trichotomy o.2 o'.2 with h' | h' | h'
        · exact disj p v hf _ _ _ _ ⟨Or.inr ⟨h, h'⟩, hsame⟩
        · exact absurd (Prod.ext h h') hne
        · exact (disj p v hf _ _ _ _ ⟨Or.inr ⟨h.symm, h'⟩, hsame.symm⟩).symm
      · exact (disj p v hf _ _ _ _ ⟨Or.inl h, hsame.symm⟩).symm)
  rw [hload]
  linarith

private lemma job_le (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ) :
    ∑ k : Fin p.nM, p.times j k ≤ v.Cmax := by
  set k0 : Fin p.nM := ⟨0, p.hnM⟩ with hk0
  have hu : (univ : Finset (Fin p.nM))
      = insert k0 (univ.filter (fun t : Fin p.nM => k0 < t)) := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, hk0,
      Fin.lt_def, Fin.ext_iff, true_iff]
    omega
  have h := S_tail_le' p v hf j k0
  have h0 := hf.hS_nn j k0
  rw [hu, Finset.sum_insert (by simp)]
  unfold tail at h
  linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf
  have hf' : Feasible p v := hf
  have hmp := machine_path p v hf'
  refine ⟨?_, fun r => hmp r, fun j => job_le p v hf' j⟩
  have hload_le : ∀ r, load p r ≤ v.Cmax := fun r => by
    have := hmp r
    have := minHead_nonneg p r
    have := minTail_nonneg p r
    linarith
  have hsum : ∑ j : Fin p.nJ, ∑ k : Fin p.nM, p.times j k = ∑ r : Fin p.nM, load p r := by
    unfold load
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact (Finset.sum_fiberwise univ (p.machines j) (p.times j)).symm
  have hle : ∑ r : Fin p.nM, load p r ≤ ∑ _r : Fin p.nM, v.Cmax :=
    Finset.sum_le_sum (fun r _ => hload_le r)
  have hnM : (0 : ℝ) < (p.nM : ℝ) := by exact_mod_cast p.hnM
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  rw [ge_iff_le, div_le_iff₀ hnM, hsum]
  linarith

end EvoCut.Jssp.CutProof
