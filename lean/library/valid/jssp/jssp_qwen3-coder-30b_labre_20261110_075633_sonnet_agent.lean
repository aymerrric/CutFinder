/- LIBRARY LABELS
name:       jssp_qwen3-coder-30b_labre_20261110_075633_sonnet_agent
claim:      valid
problem:    jssp
python:     jssp_qwen3-coder-30b_labre_20261110_075633_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut combines the strengths of both parents by using the machine capacity lower bound while incorporating disjunctive reasoning to create a tighter constraint. It retains the valid core idea that makespan must be at least the total processing time on each machine, but enhances it with temporal relationships between operations on the same machine through the existing binary variables y. This ap...
families:   machine load bound; job tail bound; operation completion bound
labels:     machine capacity (total machine load) bound on makespan; job tail-lifted makespan bound (Cmax ≥ S + p + remaining job processing); operation completion-time bound on Cmax; disjunctive machine non-overlap (big-M) consequences
techniques: backward induction along a job's route: S + p + tail ≤ Cmax using precedence constraints and the last-operation makespan constraint; tail of operation k equals p of next operation plus tail of next (recurrence), tail of last operation is 0; tail sums of nonnegative processing times are nonnegative, so S + p ≤ Cmax; binary disjunctive variable y is 0 or 1, so the big-M constraints give one of the two precedence orders on any pair of operations on the same machine; any two distinct operations on the same machine are ordered as a Pair in lexicographic order, covering both orientations; span bound by induction on cardinality: operations pairwise non-overlapping within [L,U] have total processing time ≤ U − L (peel off the earliest-starting operation); apply span bound with L = 0 and U = Cmax, using S ≥ 0 and S + p ≤ Cmax, to get machine load ≤ Cmax; rewrite the double sum with an if-condition as a sum over the filtered set of operations on the machine (sum_filter, sum over product)
summary:    The cut states that Cmax is at least the total processing time on each used machine, and at least S + p for every operation that has a later operation on its machine. The proof first shows by backward induction on a job's route that S + p + tail ≤ Cmax, then uses the binary disjunctive constraints to show operations on one machine are pairwise non-overlapping, and finally an induction peeling off the earliest operation shows their total time fits in [0, Cmax].
lines:      298 (proof part 279)
prover:     sonnet agent   source: jssp_qwen3-coder-30b_labre_20261110_075633_sonnet_agent   added: 2026-12-04
lemmas:
  def machineLoad (p : Params) (r : Fin p.nM) : ℝ
  def Cut (p : Params) (v : Vars p) : Prop
  def sageTail (p : Params) (j : Fin p.nJ) (k : Fin p.nM) : ℝ := ∑ t ∈ Finset.univ.filter (fun t : Fin p.nM => k.val < t.val), p.times j t
  def sageOps (p : Params) (r : Fin p.nM) : Finset (Fin p.nJ × Fin p.nM) := Finset.univ.filter (fun o : Fin p.nJ × Fin p.nM => p.machines o.1 o.2 = r)
  def sageLoad (p : Params) (r : Fin p.nM) : ℝ := ∑ o ∈ sageOps p r, p.times o.1 o.2
  lemma times_nonneg (p : Params) (j : Fin p.nJ) (k : Fin p.nM)
  lemma tail_nonneg (p : Params) (j : Fin p.nJ) (k : Fin p.nM)
  lemma tail_pred (p : Params) (j : Fin p.nJ) (k : Fin p.nM)
  lemma tail_last (p : Params) (j : Fin p.nJ)
  lemma S_tail_aux (p : Params) (v : Vars p) (h : Feasible p v)
  lemma S_tail_le (p : Params) (v : Vars p) (h : Feasible p v)
  lemma pairwise_of_machine (p : Params) (v : Vars p) (h : Feasible p v)
  lemma span_bound_aux (p : Params) (v : Vars p) (h : Feasible p v)
  lemma span_bound (p : Params) (v : Vars p) (h : Feasible p v)
  lemma load_le_Cmax (p : Params) (v : Vars p) (h : Feasible p v)
  lemma machineLoad_eq (p : Params) (r : Fin p.nM) : machineLoad p r = sageLoad p r
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Jssp

open BigOperators Finset

namespace EvoCut.Jssp.CutProof

/-- Total processing time of the operations assigned to machine `r`. -/
def machineLoad (p : Params) (r : Fin p.nM) : ℝ :=
  ∑ j : Fin p.nJ, ∑ k : Fin p.nM, if p.machines j k = r then p.times j k else 0

/-- The cut: machine capacity bounds, plus `Cmax ≥ S + p` for every operation that has a later operation on its machine. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ r : Fin p.nM, (∃ j : Fin p.nJ, ∃ k : Fin p.nM, p.machines j k = r) →
      machineLoad p r ≤ v.Cmax) ∧
  (∀ (j1 : Fin p.nJ) (k1 : Fin p.nM),
      (∃ (j2 : Fin p.nJ) (k2 : Fin p.nM), Pair p j1 k1 j2 k2) →
      v.S j1 k1 + p.times j1 k1 ≤ v.Cmax)

/-- Job tail: sum of processing times of later operations of the same job. -/
def sageTail (p : Params) (j : Fin p.nJ) (k : Fin p.nM) : ℝ := ∑ t ∈ Finset.univ.filter (fun t : Fin p.nM => k.val < t.val), p.times j t
/-- Operations run on machine `r`. -/
def sageOps (p : Params) (r : Fin p.nM) : Finset (Fin p.nJ × Fin p.nM) := Finset.univ.filter (fun o : Fin p.nJ × Fin p.nM => p.machines o.1 o.2 = r)
/-- Machine load: total processing time of operations on machine `r`. -/
def sageLoad (p : Params) (r : Fin p.nM) : ℝ := ∑ o ∈ sageOps p r, p.times o.1 o.2

private lemma times_nonneg (p : Params) (j : Fin p.nJ) (k : Fin p.nM) :
    0 ≤ p.times j k :=
  le_of_lt (p.htimes_pos j k)

private lemma tail_nonneg (p : Params) (j : Fin p.nJ) (k : Fin p.nM) :
    0 ≤ sageTail p j k := by
  unfold sageTail
  apply Finset.sum_nonneg
  intro t _
  exact times_nonneg p j t

private lemma tail_pred (p : Params) (j : Fin p.nJ) (k : Fin p.nM)
    (hk : k.val + 1 < p.nM) :
    sageTail p j k =
      p.times j ⟨k.val + 1, hk⟩ + sageTail p j ⟨k.val + 1, hk⟩ := by
  unfold sageTail
  have hset : Finset.univ.filter (fun t : Fin p.nM => k.val < t.val) =
      insert ⟨k.val + 1, hk⟩
        (Finset.univ.filter (fun t : Fin p.nM => k.val + 1 < t.val)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro ht
      by_cases heq : t = (⟨k.val + 1, hk⟩ : Fin p.nM)
      · exact Or.inl heq
      · exact Or.inr (by
          have hne : t.val ≠ k.val + 1 := by
            intro h
            apply heq
            exact Fin.ext h
          omega)
    · rintro (rfl | ht)
      · show k.val < (⟨k.val + 1, hk⟩ : Fin p.nM).val
        rw [show (⟨k.val + 1, hk⟩ : Fin p.nM).val = k.val + 1 from rfl]
        omega
      · omega
  have hnot : (⟨k.val + 1, hk⟩ : Fin p.nM) ∉
      Finset.univ.filter (fun t : Fin p.nM => k.val + 1 < t.val) := by
    simp
  rw [hset, Finset.sum_insert hnot]

private lemma tail_last (p : Params) (j : Fin p.nJ) :
    sageTail p j (last p) = 0 := by
  unfold sageTail
  have hempty : Finset.univ.filter
      (fun t : Fin p.nM => (last p).val < t.val) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro t _
    show ¬ (p.nM - 1 < t.val)
    have ht : t.val < p.nM := t.isLt
    have hn : 0 < p.nM := p.hnM
    omega
  rw [hempty, Finset.sum_empty]

private lemma S_tail_aux (p : Params) (v : Vars p) (h : Feasible p v)
    (j : Fin p.nJ) : ∀ (d : ℕ) (hd : d < p.nM),
    v.S j ⟨p.nM - 1 - d, by omega⟩ +
      p.times j ⟨p.nM - 1 - d, by omega⟩ +
      sageTail p j ⟨p.nM - 1 - d, by omega⟩ ≤ v.Cmax := by
  intro d
  induction d with
  | zero =>
    intro hd
    show v.S j (last p) + p.times j (last p) +
      sageTail p j (last p) ≤ v.Cmax
    rw [tail_last p j, add_zero]
    exact h.hmakespan j
  | succ d ih =>
    intro hd
    have hd' : d < p.nM := by omega
    have hn' : p.nM - 1 - d < p.nM := by omega
    have hn : p.nM - 1 - (d + 1) < p.nM := by omega
    show v.S j ⟨p.nM - 1 - (d + 1), hn⟩ +
      p.times j ⟨p.nM - 1 - (d + 1), hn⟩ +
      sageTail p j ⟨p.nM - 1 - (d + 1), hn⟩ ≤ v.Cmax
    have ih' : v.S j ⟨p.nM - 1 - d, hn'⟩ +
        p.times j ⟨p.nM - 1 - d, hn'⟩ +
        sageTail p j ⟨p.nM - 1 - d, hn'⟩ ≤ v.Cmax := ih hd'
    have hk : (⟨p.nM - 1 - (d + 1), hn⟩ : Fin p.nM).val + 1 < p.nM := by
      have he : (⟨p.nM - 1 - (d + 1), hn⟩ : Fin p.nM).val + 1 =
          p.nM - 1 - d := by
        show (p.nM - 1 - (d + 1)) + 1 = p.nM - 1 - d
        omega
      rw [he]
      exact hn'
    let k : Fin p.nM := ⟨p.nM - 1 - (d + 1), hn⟩
    have hkval : k.val + 1 = p.nM - 1 - d := by
      show (p.nM - 1 - (d + 1)) + 1 = p.nM - 1 - d
      omega
    have hFin : (⟨k.val + 1, hk⟩ : Fin p.nM) = ⟨p.nM - 1 - d, hn'⟩ :=
      Fin.ext hkval
    have ih2 : v.S j ⟨k.val + 1, hk⟩ + p.times j ⟨k.val + 1, hk⟩ +
        sageTail p j ⟨k.val + 1, hk⟩ ≤ v.Cmax := by
      rw [hFin]
      exact ih'
    have htail : sageTail p j k =
        p.times j ⟨k.val + 1, hk⟩ + sageTail p j ⟨k.val + 1, hk⟩ :=
      tail_pred p j k hk
    have hprec : v.S j k + p.times j k ≤ v.S j ⟨k.val + 1, hk⟩ :=
      h.hprec j k hk
    linarith

private lemma S_tail_le (p : Params) (v : Vars p) (h : Feasible p v)
    (j : Fin p.nJ) (k : Fin p.nM) :
    v.S j k + p.times j k + sageTail p j k ≤ v.Cmax := by
  have ht : k.val < p.nM := k.isLt
  have hnM : 0 < p.nM := p.hnM
  let d : ℕ := p.nM - 1 - k.val
  have hd : d < p.nM := by omega
  have hn : p.nM - 1 - d < p.nM := by omega
  have hval : p.nM - 1 - d = k.val := by omega
  have hFin : (⟨p.nM - 1 - d, hn⟩ : Fin p.nM) = k := Fin.ext hval
  have haux := S_tail_aux p v h j d hd
  have haux' : v.S j ⟨p.nM - 1 - d, hn⟩ +
      p.times j ⟨p.nM - 1 - d, hn⟩ +
      sageTail p j ⟨p.nM - 1 - d, hn⟩ ≤ v.Cmax := haux
  rw [hFin] at haux'
  exact haux'

private lemma pairwise_of_machine (p : Params) (v : Vars p) (h : Feasible p v)
    (r : Fin p.nM) (o1 o2 : Fin p.nJ × Fin p.nM)
    (h1 : o1 ∈ sageOps p r) (h2 : o2 ∈ sageOps p r) (hne : o1 ≠ o2) :
    v.S o1.1 o1.2 + p.times o1.1 o1.2 ≤ v.S o2.1 o2.2 ∨
      v.S o2.1 o2.2 + p.times o2.1 o2.2 ≤ v.S o1.1 o1.2 := by
  have hmach1 : p.machines o1.1 o1.2 = r := (Finset.mem_filter.mp h1).2
  have hmach2 : p.machines o2.1 o2.2 = r := (Finset.mem_filter.mp h2).2
  have hmach_eq : p.machines o1.1 o1.2 = p.machines o2.1 o2.2 := by
    rw [hmach1, hmach2]
  have hlex : (o1.1 < o2.1 ∨ (o1.1 = o2.1 ∧ o1.2 < o2.2)) ∨
      (o2.1 < o1.1 ∨ (o2.1 = o1.1 ∧ o2.2 < o1.2)) := by
    rcases lt_trichotomy o1.1 o2.1 with hj_lt | hj_eq | hj_gt
    · exact Or.inl (Or.inl hj_lt)
    · rcases lt_trichotomy o1.2 o2.2 with hk_lt | hk_eq | hk_gt
      · exact Or.inl (Or.inr ⟨hj_eq, hk_lt⟩)
      · exfalso
        have hoeq : o1 = o2 := Prod.ext_iff.mpr ⟨hj_eq, hk_eq⟩
        exact hne hoeq
      · exact Or.inr (Or.inr ⟨hj_eq.symm, hk_gt⟩)
    · exact Or.inr (Or.inl hj_gt)
  have hPair_or : Pair p o1.1 o1.2 o2.1 o2.2 ∨ Pair p o2.1 o2.2 o1.1 o1.2 := by
    unfold Pair
    rcases hlex with hh | hh
    · left
      exact ⟨hh, hmach_eq⟩
    · right
      exact ⟨hh, hmach_eq.symm⟩
  rcases hPair_or with hP | hP
  · rcases h.hy_bin _ _ _ _ hP with hy | hy
    · have hd := h.hdisj2 _ _ _ _ hP
      rw [hy] at hd
      simp only [Int.cast_zero, mul_zero, add_zero] at hd
      exact Or.inr hd
    · have hd := h.hdisj1 _ _ _ _ hP
      rw [hy] at hd
      simp only [Int.cast_one, sub_self, mul_zero, add_zero] at hd
      exact Or.inl hd
  · rcases h.hy_bin _ _ _ _ hP with hy | hy
    · have hd := h.hdisj2 _ _ _ _ hP
      rw [hy] at hd
      simp only [Int.cast_zero, mul_zero, add_zero] at hd
      exact Or.inl hd
    · have hd := h.hdisj1 _ _ _ _ hP
      rw [hy] at hd
      simp only [Int.cast_one, sub_self, mul_zero, add_zero] at hd
      exact Or.inr hd

private lemma span_bound_aux (p : Params) (v : Vars p) (h : Feasible p v)
    (n : ℕ) : ∀ (s : Finset (Fin p.nJ × Fin p.nM)) (L U : ℝ),
    s.card ≤ n → L ≤ U →
    (∀ o ∈ s, L ≤ v.S o.1 o.2) →
    (∀ o ∈ s, v.S o.1 o.2 + p.times o.1 o.2 ≤ U) →
    (∀ o1 ∈ s, ∀ o2 ∈ s, o1 ≠ o2 →
      v.S o1.1 o1.2 + p.times o1.1 o1.2 ≤ v.S o2.1 o2.2 ∨
      v.S o2.1 o2.2 + p.times o2.1 o2.2 ≤ v.S o1.1 o1.2) →
    ∑ o ∈ s, p.times o.1 o.2 ≤ U - L := by
  induction n with
  | zero =>
    intro s L U hcard hLU hL hU hdisj
    have hempty : s = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty, Finset.sum_empty]
    simp
    linarith
  | succ n ih =>
    intro s L U hcard hLU hL hU hdisj
    by_cases hsempty : s = ∅
    · rw [hsempty, Finset.sum_empty]
      simp
      linarith
    · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsempty
      obtain ⟨m, hm, hmin⟩ :=
        Finset.exists_min_image s (fun o => v.S o.1 o.2) hne
      have hSm_le : ∀ a ∈ s, v.S m.1 m.2 ≤ v.S a.1 a.2 :=
        fun a ha => hmin a ha
      have hcard' : (s.erase m).card ≤ n := by
        have hc : (s.erase m).card = s.card - 1 :=
          Finset.card_erase_of_mem hm
        omega
      have hfirst : ∀ o ∈ s.erase m,
          v.S m.1 m.2 + p.times m.1 m.2 ≤ v.S o.1 o.2 := by
        intro o ho
        have ho_mem : o ∈ s := Finset.mem_of_mem_erase ho
        have hm_ne : m ≠ o := Ne.symm (Finset.ne_of_mem_erase ho)
        have hle_o : v.S m.1 m.2 ≤ v.S o.1 o.2 := hSm_le o ho_mem
        rcases hdisj m hm o ho_mem hm_ne with hle | hle
        · exact hle
        · exfalso
          have hpos : 0 < p.times o.1 o.2 := p.htimes_pos _ _
          linarith
      have hEmU : v.S m.1 m.2 + p.times m.1 m.2 ≤ U := hU m hm
      let L' : ℝ := v.S m.1 m.2 + p.times m.1 m.2
      have hL'U : L' ≤ U := hEmU
      have hL's : ∀ o ∈ s.erase m, L' ≤ v.S o.1 o.2 :=
        fun o ho => hfirst o ho
      have hU's : ∀ o ∈ s.erase m, v.S o.1 o.2 + p.times o.1 o.2 ≤ U :=
        fun o ho => hU o (Finset.mem_of_mem_erase ho)
      have hdisj' : ∀ o1 ∈ s.erase m, ∀ o2 ∈ s.erase m, o1 ≠ o2 →
          v.S o1.1 o1.2 + p.times o1.1 o1.2 ≤ v.S o2.1 o2.2 ∨
          v.S o2.1 o2.2 + p.times o2.1 o2.2 ≤ v.S o1.1 o1.2 := by
        intro o1 ho1 o2 ho2 hne2
        exact hdisj o1 (Finset.mem_of_mem_erase ho1)
          o2 (Finset.mem_of_mem_erase ho2) hne2
      have ih_le := ih (s.erase m) L' U hcard' hL'U hL's hU's hdisj'
      have hsum_eq : ∑ o ∈ s, p.times o.1 o.2 =
          (∑ o ∈ s.erase m, p.times o.1 o.2) + p.times m.1 m.2 := by
        rw [← Finset.add_sum_erase s _ hm, add_comm]
      have hLm : L ≤ v.S m.1 m.2 := hL m hm
      linarith

private lemma span_bound (p : Params) (v : Vars p) (h : Feasible p v)
    (s : Finset (Fin p.nJ × Fin p.nM)) (L U : ℝ) (hLU : L ≤ U)
    (hL : ∀ o ∈ s, L ≤ v.S o.1 o.2)
    (hU : ∀ o ∈ s, v.S o.1 o.2 + p.times o.1 o.2 ≤ U)
    (hdisj : ∀ o1 ∈ s, ∀ o2 ∈ s, o1 ≠ o2 →
      v.S o1.1 o1.2 + p.times o1.1 o1.2 ≤ v.S o2.1 o2.2 ∨
      v.S o2.1 o2.2 + p.times o2.1 o2.2 ≤ v.S o1.1 o1.2) :
    ∑ o ∈ s, p.times o.1 o.2 ≤ U - L :=
  span_bound_aux p v h s.card s L U le_rfl hLU hL hU hdisj

private lemma load_le_Cmax (p : Params) (v : Vars p) (h : Feasible p v)
    (r : Fin p.nM) : sageLoad p r ≤ v.Cmax := by
  unfold sageLoad
  have h0U : (0 : ℝ) ≤ v.Cmax := h.hCmax_nn
  have hL : ∀ o ∈ sageOps p r, (0 : ℝ) ≤ v.S o.1 o.2 :=
    fun o _ => h.hS_nn _ _
  have hU : ∀ o ∈ sageOps p r, v.S o.1 o.2 + p.times o.1 o.2 ≤ v.Cmax := by
    intro o ho
    have htail := S_tail_le p v h o.1 o.2
    have htnn := tail_nonneg p o.1 o.2
    linarith
  have hdisj : ∀ o1 ∈ sageOps p r, ∀ o2 ∈ sageOps p r, o1 ≠ o2 →
      v.S o1.1 o1.2 + p.times o1.1 o1.2 ≤ v.S o2.1 o2.2 ∨
      v.S o2.1 o2.2 + p.times o2.1 o2.2 ≤ v.S o1.1 o1.2 := by
    intro o1 h1 o2 h2 hne
    exact pairwise_of_machine p v h r o1 o2 h1 h2 hne
  have hle := span_bound p v h (sageOps p r) 0 v.Cmax h0U hL hU hdisj
  simp at hle ⊢
  linarith

private lemma machineLoad_eq (p : Params) (r : Fin p.nM) : machineLoad p r = sageLoad p r := by
  unfold machineLoad sageLoad sageOps
  rw [Finset.sum_filter, Fintype.sum_prod_type]

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hF : Feasible p v := h
  refine ⟨fun r _ => ?_, fun j1 k1 _ => ?_⟩
  · rw [machineLoad_eq]; exact load_le_Cmax p v hF r
  · have h1 := S_tail_le p v hF j1 k1
    have h2 := tail_nonneg p j1 k1
    linarith

end EvoCut.Jssp.CutProof
