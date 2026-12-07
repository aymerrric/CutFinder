/- LIBRARY LABELS
name:       jssp_qwen3-coder-30b_sole_20261111_130920_sonnet_agent
claim:      valid
problem:    jssp
python:     jssp_qwen3-coder-30b_sole_20261111_130920_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This complementary cut combines the strengths of both parents by creating a hybrid constraint that leverages job completion times, machine load bounds, and critical path analysis. It introduces a novel lifting mechanism that considers the maximum processing time across all operations while also incorporating machine-specific constraints from the critical path analysis. The cut is valid because it ...
families:   job tail bound; machine load bound; average load bound; operation completion bound
labels:     makespan lower bound from job tail (last operation completion); machine load lower bound; average machine load bound (total processing / number of machines); single operation processing time bound; job-tail lower bound (start + remaining processing); disjunctive machine capacity (span) bound
techniques: backward induction on operation index: S + p + tail of remaining ops <= Cmax via job precedence chain; tail recursion: tail(k) = p(k+1) + tail(k+1), tail(last) = 0; tail is nonnegative since processing times are positive; binary disjunctive variable y selects one of two big-M precedence constraints, giving pairwise non-overlap on the same machine; two distinct operations on one machine are ordered by lexicographic (job, op) pair, so one of the Pair orientations applies; span bound by induction on set size: remove earliest-starting op, remaining ops start after its completion, so sum of times <= U - L; machine load sum fits in window [0, Cmax] since all ops start >= 0 and finish <= Cmax; sum of machine loads over machines equals total processing time (fiberwise sum over machines), then pigeonhole average <= Cmax
summary:    The cut states that Cmax is at least each job's last-operation completion, each used machine's total load, each single operation time, the average machine load, and start-plus-tail style bounds. The proof first shows by backward induction along the job chain that S + p + tail ≤ Cmax, then bounds each machine's load via a span argument on pairwise non-overlapping operations in [0, Cmax], and derives the average bound by summing loads over machines.
lines:      348 (proof part 323)
prover:     sonnet agent   source: jssp_qwen3-coder-30b_sole_20261111_130920_sonnet_agent   added: 2026-12-04
lemmas:
  def machUsed (p : Params) (i : Fin p.nM) : Prop
  def Cut (p : Params) (v : Vars p) : Prop
  def sageTail (p : Params) (j : Fin p.nJ) (k : Fin p.nM) : ℝ
  def sageOps (p : Params) (r : Fin p.nM) : Finset (Fin p.nJ × Fin p.nM)
  def sageLoad (p : Params) (r : Fin p.nM) : ℝ := ∑ o ∈ sageOps p r, p.times o.1 o.2
  lemma tail_nonneg (p : Params) (j : Fin p.nJ) (k : Fin p.nM)
  lemma tail_pred (p : Params) (j : Fin p.nJ) (k : Fin p.nM)
  lemma tail_last (p : Params) (j : Fin p.nJ)
  lemma S_tail_aux (p : Params) (v : Vars p) (h : Feasible p v)
  lemma S_tail_le (p : Params) (v : Vars p) (h : Feasible p v)
  lemma pairwise_of_machine (p : Params) (v : Vars p) (h : Feasible p v)
  lemma span_bound_aux (p : Params) (v : Vars p) (h : Feasible p v)
  lemma span_bound (p : Params) (v : Vars p) (h : Feasible p v)
  lemma load_le_Cmax (p : Params) (v : Vars p) (h : Feasible p v)
  lemma sum_load_eq (p : Params)
  lemma average_le (p : Params) (v : Vars p) (h : Feasible p v)
  lemma machLoad_eq (p : Params) (r : Fin p.nM) : machLoad p r = sageLoad p r
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Jssp

open BigOperators Finset

namespace EvoCut.Jssp.CutProof

/-- Load of machine `i`: total processing time of the operations that use it. -/
noncomputable def machLoad (p : Params) (i : Fin p.nM) : ℝ :=
  ∑ j : Fin p.nJ, ∑ k : Fin p.nM, if p.machines j k = i then p.times j k else 0

/-- Machine `i` is used by at least one operation (a key of `machine_loads` in Python). -/
def machUsed (p : Params) (i : Fin p.nM) : Prop :=
  ∃ (j : Fin p.nJ) (k : Fin p.nM), p.machines j k = i

/-- The cut: every constraint added by the Python code, as a conjunction. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ j : Fin p.nJ, v.S j (last p) + p.times j (last p) ≤ v.Cmax) ∧
  (∀ i : Fin p.nM, machUsed p i → machLoad p i ≤ v.Cmax) ∧
  (∀ i : Fin p.nM, machUsed p i → machLoad p i ≤ v.Cmax) ∧
  (∀ (j : Fin p.nJ) (k : Fin p.nM), p.times j k ≤ v.Cmax) ∧
  ((∑ j : Fin p.nJ, ∑ k : Fin p.nM, p.times j k) / (p.nM : ℝ) ≤ v.Cmax) ∧
  (∀ (j : Fin p.nJ) (k : Fin p.nM) (i : Fin p.nM), machUsed p i →
    p.times j k + (machLoad p i - p.times j k) ≤ v.Cmax)

def sageTail (p : Params) (j : Fin p.nJ) (k : Fin p.nM) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin p.nM => k.val < t.val), p.times j t
def sageOps (p : Params) (r : Fin p.nM) : Finset (Fin p.nJ × Fin p.nM) :=
  Finset.univ.filter (fun o : Fin p.nJ × Fin p.nM => p.machines o.1 o.2 = r)
def sageLoad (p : Params) (r : Fin p.nM) : ℝ := ∑ o ∈ sageOps p r, p.times o.1 o.2

private lemma tail_nonneg (p : Params) (j : Fin p.nJ) (k : Fin p.nM) :
    0 ≤ sageTail p j k := by
  unfold sageTail
  apply Finset.sum_nonneg
  intro t _
  exact le_of_lt (p.htimes_pos j t)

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

private lemma sum_load_eq (p : Params) :
    ∑ r : Fin p.nM, sageLoad p r = bigM p := by
  unfold sageLoad bigM sageOps
  have hfib : (∑ r ∈ (Finset.univ : Finset (Fin p.nM)),
      ∑ o ∈ Finset.univ.filter
        (fun o : Fin p.nJ × Fin p.nM => p.machines o.1 o.2 = r),
        p.times o.1 o.2)
      = ∑ o ∈ (Finset.univ : Finset (Fin p.nJ × Fin p.nM)), p.times o.1 o.2 :=
    Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ _) _
  have h1 : (∑ r : Fin p.nM,
      ∑ o ∈ Finset.univ.filter
        (fun o : Fin p.nJ × Fin p.nM => p.machines o.1 o.2 = r),
        p.times o.1 o.2)
      = (∑ r ∈ (Finset.univ : Finset (Fin p.nM)),
      ∑ o ∈ Finset.univ.filter
        (fun o : Fin p.nJ × Fin p.nM => p.machines o.1 o.2 = r),
        p.times o.1 o.2) := rfl
  have h2 : (∑ o ∈ (Finset.univ : Finset (Fin p.nJ × Fin p.nM)), p.times o.1 o.2)
      = (∑ o : Fin p.nJ × Fin p.nM, p.times o.1 o.2) := rfl
  have hprod : (∑ o : Fin p.nJ × Fin p.nM, p.times o.1 o.2)
      = ∑ j : Fin p.nJ, ∑ k : Fin p.nM, p.times j k :=
    Fintype.sum_prod_type _
  rw [h1, hfib, h2, hprod]

private lemma average_le (p : Params) (v : Vars p) (h : Feasible p v) :
    bigM p / (p.nM : ℝ) ≤ v.Cmax := by
  have hpos : (0 : ℝ) < (p.nM : ℝ) := by
    have hn : 0 < p.nM := p.hnM
    exact_mod_cast hn
  have hload : ∀ r : Fin p.nM, sageLoad p r ≤ v.Cmax :=
    fun r => load_le_Cmax p v h r
  have hsum_eq := sum_load_eq p
  have hbig : bigM p ≤ (p.nM : ℝ) * v.Cmax := by
    rw [← hsum_eq]
    calc ∑ r : Fin p.nM, sageLoad p r
        ≤ ∑ _r : Fin p.nM, v.Cmax :=
          Finset.sum_le_sum (fun r _ => hload r)
      _ = (p.nM : ℝ) * v.Cmax := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
  rw [div_le_iff₀ hpos]
  have hcomm : (p.nM : ℝ) * v.Cmax = v.Cmax * (p.nM : ℝ) := mul_comm _ _
  linarith

private lemma machLoad_eq (p : Params) (r : Fin p.nM) : machLoad p r = sageLoad p r := by
  unfold machLoad sageLoad sageOps
  rw [Finset.sum_filter, Fintype.sum_prod_type]

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hF : Feasible p v := h
  have hload : ∀ i, machLoad p i ≤ v.Cmax := fun i => by
    rw [machLoad_eq]; exact load_le_Cmax p v hF i
  refine ⟨hF.hmakespan, fun i _ => hload i, fun i _ => hload i, fun j k => ?_,
    average_le p v hF, fun j k i _ => ?_⟩
  · have h1 := S_tail_le p v hF j k
    have h2 := tail_nonneg p j k
    have h3 := hF.hS_nn j k
    linarith
  · have := hload i
    linarith

end EvoCut.Jssp.CutProof
