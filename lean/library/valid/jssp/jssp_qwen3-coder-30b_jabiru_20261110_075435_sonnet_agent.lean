/- LIBRARY LABELS
name:       jssp_qwen3-coder-30b_jabiru_20261110_075435_sonnet_agent
claim:      valid
problem:    jssp
python:     jssp_qwen3-coder-30b_jabiru_20261110_075435_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This hybrid cut combines the transitive reasoning approach from Parent 1 with the valid closure structure from Parent 2. It uses the transitive relationship concept to strengthen bounds on makespan, but applies it in a way that only uses existing disjunctive variables rather than introducing new ones. The cut considers not just direct successor operations but also builds upon the fundamental disju...
families:   disjunctive pairs; job tail bound
labels:     disjunctive precedence (big-M); machine-sequence tail bound on Cmax; lifted makespan bound with successor processing times; job-tail lifted makespan bound; disjunctive pair ordering with binary y
techniques: big-M disjunctive row holds directly from the feasibility hypothesis for each ordered pair; job tail (sum of later processing times) satisfies a recurrence tail(k) = p(k+1) + tail(k+1); backward induction along a job shows S + p + tail ≤ Cmax using precedence and the makespan row; operations on one machine are pairwise non-overlapping, derived from y binary and both big-M rows; sum of p·y over pairs rewrites as a sum of processing times over the set of operations with y = 1; induction on set size removing the earliest-starting operation shows total processing time ≤ U − L when intervals are disjoint within [L, U]; operations after j1,k1 with y = 1 start no earlier than S + p, so they fit in the window [S+p, Cmax]; positive processing times and tail nonnegativity let each operation's end bound by Cmax
summary:    The cut restates the big-M disjunctive rows for every pair and adds, for each operation with a later partner on its machine, the bound Cmax ≥ S + p + Σ p[j2,k2]·y[j1,k1,j2,k2], i.e. the operation plus all operations sequenced after it on the machine fit before the makespan. The proof collects the operations with y = 1 into a set, shows they are pairwise disjoint in time and lie in the window [S+p, Cmax] (using the backward-induction job-tail bound), and applies an induction removing the earliest-starting operation to bound their total processing time by the window length.
lines:      317 (proof part 297)
prover:     sonnet agent   source: jssp_qwen3-coder-30b_jabiru_20261110_075435_sonnet_agent   added: 2026-12-04
lemmas:
  def sageTail (p : Params) (j : Fin p.nJ) (k : Fin p.nM) : ℝ := ∑ t ∈ Finset.univ.filter (fun t : Fin p.nM => k.val < t.val), p.times j t
  def sageOps (p : Params) (r : Fin p.nM) : Finset (Fin p.nJ × Fin p.nM) := Finset.univ.filter (fun o : Fin p.nJ × Fin p.nM => p.machines o.1 o.2 = r)
  lemma times_nonneg (p : Params) (j : Fin p.nJ) (k : Fin p.nM)
  lemma tail_nonneg (p : Params) (j : Fin p.nJ) (k : Fin p.nM)
  lemma tail_pred (p : Params) (j : Fin p.nJ) (k : Fin p.nM)
  lemma tail_last (p : Params) (j : Fin p.nJ)
  lemma S_tail_aux (p : Params) (v : Vars p) (h : Feasible p v)
  lemma S_tail_le (p : Params) (v : Vars p) (h : Feasible p v)
  lemma pairwise_of_machine (p : Params) (v : Vars p) (h : Feasible p v)
  lemma span_bound_aux (p : Params) (v : Vars p) (h : Feasible p v)
  lemma span_bound (p : Params) (v : Vars p) (h : Feasible p v)
  lemma cut_second (p : Params) (v : Vars p) (h : Feasible p v)
  theorem cut_valid : formulation.ValidCut Cut
  theorem cut_safe : formulation.SafeCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Jssp

open BigOperators Finset

namespace EvoCut.Jssp.CutProof

open Classical in
/-- The cut: the repeated `disj1`-style rows on every pair, and for each operation with a later partner on its machine, `Cmax ≥ S + p + Σ p[j2,k2]·y[j1,k1,j2,k2]`. -/
noncomputable def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ (j1 : Fin p.nJ) (k1 : Fin p.nM) (j2 : Fin p.nJ) (k2 : Fin p.nM),
    Pair p j1 k1 j2 k2 →
    v.S j1 k1 + p.times j1 k1 ≤ v.S j2 k2 + bigM p * (1 - (v.y j1 k1 j2 k2 : ℝ))) ∧
  (∀ (j1 : Fin p.nJ) (k1 : Fin p.nM),
    (∃ (j2 : Fin p.nJ) (k2 : Fin p.nM), Pair p j1 k1 j2 k2) →
    v.S j1 k1 + p.times j1 k1 +
      ∑ j2 : Fin p.nJ, ∑ k2 : Fin p.nM,
        (if Pair p j1 k1 j2 k2 then p.times j2 k2 * (v.y j1 k1 j2 k2 : ℝ) else 0)
      ≤ v.Cmax)

/-- Job tail: sum of processing times of later operations of the same job. -/
def sageTail (p : Params) (j : Fin p.nJ) (k : Fin p.nM) : ℝ := ∑ t ∈ Finset.univ.filter (fun t : Fin p.nM => k.val < t.val), p.times j t
/-- Operations run on machine `r`. -/
def sageOps (p : Params) (r : Fin p.nM) : Finset (Fin p.nJ × Fin p.nM) := Finset.univ.filter (fun o : Fin p.nJ × Fin p.nM => p.machines o.1 o.2 = r)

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

open Classical in
private lemma cut_second (p : Params) (v : Vars p) (h : Feasible p v)
    (j1 : Fin p.nJ) (k1 : Fin p.nM) :
    v.S j1 k1 + p.times j1 k1 +
      ∑ j2 : Fin p.nJ, ∑ k2 : Fin p.nM,
        (if Pair p j1 k1 j2 k2 then p.times j2 k2 * (v.y j1 k1 j2 k2 : ℝ) else 0)
      ≤ v.Cmax := by
  set T : Finset (Fin p.nJ × Fin p.nM) :=
    Finset.univ.filter (fun o => Pair p j1 k1 o.1 o.2 ∧ v.y j1 k1 o.1 o.2 = 1) with hT
  have hsum : ∑ j2 : Fin p.nJ, ∑ k2 : Fin p.nM,
        (if Pair p j1 k1 j2 k2 then p.times j2 k2 * (v.y j1 k1 j2 k2 : ℝ) else 0)
      = ∑ o ∈ T, p.times o.1 o.2 := by
    rw [hT, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j2 _ => Finset.sum_congr rfl (fun k2 _ => ?_))
    by_cases hP : Pair p j1 k1 j2 k2
    · rcases h.hy_bin _ _ _ _ hP with hy | hy
      · simp [hP, hy]
      · simp [hP, hy]
    · simp [hP]
  rw [hsum]
  have hC1 : v.S j1 k1 + p.times j1 k1 ≤ v.Cmax := by
    have := S_tail_le p v h j1 k1
    have := tail_nonneg p j1 k1
    linarith
  have hspan := span_bound p v h T (v.S j1 k1 + p.times j1 k1) v.Cmax hC1
    (by
      intro o ho
      obtain ⟨hP, hy⟩ := (Finset.mem_filter.mp ho).2
      have hd := h.hdisj1 _ _ _ _ hP
      rw [hy] at hd
      simpa using hd)
    (by
      intro o _
      have := S_tail_le p v h o.1 o.2
      have := tail_nonneg p o.1 o.2
      linarith)
    (by
      intro o1 ho1 o2 ho2 hne
      obtain ⟨hP1, _⟩ := (Finset.mem_filter.mp ho1).2
      obtain ⟨hP2, _⟩ := (Finset.mem_filter.mp ho2).2
      refine pairwise_of_machine p v h (p.machines j1 k1) o1 o2 ?_ ?_ hne
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP1.2.symm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP2.2.symm⟩)
  linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  have hF : Feasible p v := h
  exact ⟨fun j1 k1 j2 k2 hP => hF.hdisj1 _ _ _ _ hP, fun j1 k1 _ => cut_second p v hF j1 k1⟩

theorem cut_safe : formulation.SafeCut Cut :=
  (cut_valid).safe

end EvoCut.Jssp.CutProof
