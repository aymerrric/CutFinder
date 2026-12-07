/- LIBRARY LABELS
name:       jssp_muse-spark-1.3-contributor_requin_20261111_110525_sonnet_agent
claim:      valid
problem:    jssp
python:     jssp_muse-spark-1.3-contributor_requin_20261111_110525_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Keep Parent-1's light skeleton — one Jackson bottleneck per machine, one successor-clique S[v]+p[v]+sum-after+tmin<=Cmax and one predecessor S[v]>=hmin+sum-before per operation, one predecessor-star chain per machine, and one-y conditional pair rows — but replace its risky min-head+load+min-tail bottleneck by Parent-2's distinct first/last bound min_{f!=l}head[f]+load+tail[l] with second-minimum c...
families:   head + load + tail bound; machine load bound; sum of heads or tails
labels:     machine-based makespan lower bound (head + load + tail); one-machine relaxation bound (Jackson preemptive / head-tail dbound); pairwise disjunctive makespan bound with big-M on precedence order; head-sum lower bound on total start times per machine; tail-sum upper bound on start times via Cmax per machine; job-head/tail start-time and completion bounds (S >= head, S + p + tail <= Cmax)
techniques: start time of an operation is at least the sum of processing times of its job predecessors (head), by induction on operation index; start plus processing plus tail is at most Cmax, by backward induction along the job; pairwise disjoint intervals of positive length inside [a,b] have total length at most b-a; two operations on the same machine are disjoint: one finishes before the other starts (from y binary and big-M disjunctive constraints); bef indicator is binary and bef(a,b)+bef(b,a)=1 for distinct operations on one machine; sum of processing times weighted by a 0/1 indicator equals sum over the filtered set where the indicator is 1; successors of an operation on its machine fit between its start+p and Cmax minus the minimum tail (succ_gen); predecessors of an operation on its machine fit between the minimum head and its start (pred_gen)
summary:    The cut collects valid inequalities for JSSP: per-machine makespan bounds from heads, loads and tails (single, subset, triple, pair and erase-one-op dbound variants), a pair-ordering disjunctive bound with big-M, and head/tail sum constraints on start times, plus per-operation bounds. The proof takes any feasible point and shows it satisfies each inequality directly, using head <= S and S + p + tail <= Cmax, disjointness of same-machine operations, and an interval-packing lemma on the set of operations before or after a given operation.
lines:      897 (proof part 719)
prover:     sonnet agent   source: jssp_muse-spark-1.3-contributor_requin_20261111_110525_sonnet_agent   added: 2026-12-04
lemmas:
  abbrev Op (p : Params) := Fin p.nJ × Fin p.nM
  def lexLt {p : Params} (a b : Op p) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
  def pt (p : Params) (o : Op p) : ℝ := p.times o.1 o.2
  def hd (p : Params) (o : Op p) : ℝ
  def tl (p : Params) (o : Op p) : ℝ
  def opsOf (p : Params) (mm : Fin p.nM) : Finset (Op p)
  def minD {α : Type} (s : Finset α) (f : α → ℝ) (d : ℝ) : ℝ
  def h0f (p : Params) (mm : Fin p.nM) : ℝ := minD (opsOf p mm) (hd p) 0
  def hsf (p : Params) (mm : Fin p.nM) : ℝ
  def Chf (p : Params) (mm : Fin p.nM) : Finset (Op p)
  def t0f (p : Params) (mm : Fin p.nM) : ℝ := minD (opsOf p mm) (tl p) 0
  def tsf (p : Params) (mm : Fin p.nM) : ℝ
  def Ctf (p : Params) (mm : Fin p.nM) : Finset (Op p)
  def bef (p : Params) (v : Vars p) (a b : Op p) : ℝ
  def dbound (p : Params) (Q : Finset (Op p)) : ℝ
  def hAB (p : Params) (a b : Op p) : ℝ := hd p a + pt p a + pt p b + tl p
  def pairLow (p : Params) (a b : Op p) : ℝ := min (hAB p a b) (hAB p b a)
  def pairHigh (p : Params) (a b : Op p) : ℝ := max (hAB p a b) (hAB p b a)
  def hsuf (p : Params) (mm : Fin p.nM) (a : Op p) : Finset (Op p)
  def tsuf (p : Params) (mm : Fin p.nM) (a : Op p) : Finset (Op p)
  def bestSet (p : Params) (mm : Fin p.nM) : Set ℝ
  def bestOf (p : Params) (mm : Fin p.nM) : ℝ := sSup (bestSet p mm)
  def keyLt (p : Params) (a b : Op p) : Prop
  def key2Lt (p : Params) (a b : Op p) : Prop
  def Cut (p : Params) (v : Vars p) : Prop
  lemma ptpos (p : Params) (o : Op p) : 0 < pt p o := p.htimes_pos o.1 o.2
  lemma mem_opsOf (p : Params) (mm : Fin p.nM) (u : Op p)
  lemma filter_lt_succ' {m : ℕ} (n : ℕ) (hn : n + 1 < m)
  lemma filter_gt_succ' {m : ℕ} (k : Fin m) (hk : k.val + 1 < m)
  lemma hd_le_S (p : Params) (v : Vars p) (hf : Feasible p v) (o : Op p)
  lemma S_tl_le (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ)
  lemma S_tl (p : Params) (v : Vars p) (hf : Feasible p v) (o : Op p)
  lemma intervals {ι : Type*} [DecidableEq ι] (s len : ι → ℝ) (hlen : ∀ i, 0 < len i)
  lemma disj_ops (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Op p)
  lemma lexLt_asymm {p : Params} {a b : Op p} (h : lexLt a b) : ¬ lexLt b a
  lemma lexLt_irrefl {p : Params} (a : Op p) : ¬ lexLt a a
  lemma lexLt_total {p : Params} {a b : Op p} (h : a ≠ b) : lexLt a b ∨ lexLt b a
  lemma bef_lt (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Op p)
  lemma bef_cases (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Op p) (hne : a ≠ b)
  lemma bef_01 (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Op p) (hne : a ≠ b)
  lemma bef_one_le (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Op p) (hne : a ≠ b)
  lemma bef_swap (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Op p) (hne : a ≠ b)
  lemma minD_le {α : Type} (s : Finset α) (f : α → ℝ) (d : ℝ) (u : α) (hu : u ∈ s)
  lemma h0_le (p : Params) (mm : Fin p.nM) (u : Op p) (hu : u ∈ opsOf p mm)
  lemma t0_le (p : Params) (mm : Fin p.nM) (u : Op p) (hu : u ∈ opsOf p mm)
  lemma hs_le (p : Params) (mm : Fin p.nM) (u : Op p) (hu : u ∈ opsOf p mm)
  lemma ts_le (p : Params) (mm : Fin p.nM) (u : Op p) (hu : u ∈ opsOf p mm)
  lemma sum_ind {p : Params} (T : Finset (Op p)) (b : Op p → ℝ)
  lemma succ_gen (p : Params) (v : Vars p) (hf : Feasible p v) (mm : Fin p.nM) (o : Op p)
  lemma pred_gen (p : Params) (v : Vars p) (hf : Feasible p v) (mm : Fin p.nM) (o : Op p)
  lemma dbound_le (p : Params) (v : Vars p) (hf : Feasible p v) (mm : Fin p.nM)
  lemma hAB_le (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Op p)
  lemma pairLow_le (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Op p)
  lemma bestOf_le (p : Params) (v : Vars p) (hf : Feasible p v) (mm : Fin p.nM)
  lemma pairs_sum {p : Params} (T : Finset (Op p)) (g m : Op p → Op p → ℝ)
  lemma cut_valid_aux : formulation.ValidCut Cut
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Jssp

open BigOperators Finset

namespace EvoCut.Jssp.CutProof

open scoped Classical

/-- An operation `(j, k)` of the instance. -/
abbrev Op (p : Params) := Fin p.nJ × Fin p.nM

/-- Lexicographic strict order on operations (Python tuple order, as in `Pair`). -/
def lexLt {p : Params} (a b : Op p) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- Processing time of an operation. -/
noncomputable def pt (p : Params) (o : Op p) : ℝ := p.times o.1 o.2

/-- `head[j,k]`: total time of the earlier operations of the job. -/
noncomputable def hd (p : Params) (o : Op p) : ℝ :=
  ∑ k ∈ (Finset.univ : Finset (Fin p.nM)).filter (fun k => k < o.2), p.times o.1 k

/-- `tail[j,k]`: total time of the later operations of the job. -/
noncomputable def tl (p : Params) (o : Op p) : ℝ :=
  ∑ k ∈ (Finset.univ : Finset (Fin p.nM)).filter (fun k => o.2 < k), p.times o.1 k

/-- `machine_ops[mm]`. -/
noncomputable def opsOf (p : Params) (mm : Fin p.nM) : Finset (Op p) :=
  (Finset.univ : Finset (Op p)).filter (fun o => p.machines o.1 o.2 = mm)

/-- Minimum of `f` over `s`, or the default `d` if `s` is empty. -/
noncomputable def minD {α : Type} (s : Finset α) (f : α → ℝ) (d : ℝ) : ℝ :=
  if h : s.Nonempty then s.inf' h f else d

/-- `h0_of[mm]`. -/
noncomputable def h0f (p : Params) (mm : Fin p.nM) : ℝ := minD (opsOf p mm) (hd p) 0

/-- `hstar_of[mm]`. -/
noncomputable def hsf (p : Params) (mm : Fin p.nM) : ℝ :=
  minD ((opsOf p mm).filter (fun o => h0f p mm < hd p o)) (hd p) (h0f p mm)

/-- `Ch_of[mm]`. -/
noncomputable def Chf (p : Params) (mm : Fin p.nM) : Finset (Op p) :=
  (opsOf p mm).filter (fun o => hd p o = h0f p mm)

/-- `t0_of[mm]`. -/
noncomputable def t0f (p : Params) (mm : Fin p.nM) : ℝ := minD (opsOf p mm) (tl p) 0

/-- `tstar_of[mm]`. -/
noncomputable def tsf (p : Params) (mm : Fin p.nM) : ℝ :=
  minD ((opsOf p mm).filter (fun o => t0f p mm < tl p o)) (tl p) (t0f p mm)

/-- `Ct_of[mm]`. -/
noncomputable def Ctf (p : Params) (mm : Fin p.nM) : Finset (Op p) :=
  (opsOf p mm).filter (fun o => tl p o = t0f p mm)

/-- The indicator (as a real) that `a` runs before `b`, in terms of `y` on ordered pairs. -/
noncomputable def bef (p : Params) (v : Vars p) (a b : Op p) : ℝ :=
  if lexLt a b then (v.y a.1 a.2 b.1 b.2 : ℝ) else 1 - (v.y b.1 b.2 a.1 a.2 : ℝ)

/-- `_dbound(Q)`: empty gives 0, singleton gives head+p+tail, else load + min over f≠l of head f + tail l. -/
noncomputable def dbound (p : Params) (Q : Finset (Op p)) : ℝ :=
  if Q.card = 1 then ∑ o ∈ Q, (hd p o + pt p o + tl p o)
  else if h : ((Q ×ˢ Q).filter (fun x => x.1 ≠ x.2)).Nonempty then
    (∑ o ∈ Q, pt p o) + ((Q ×ˢ Q).filter (fun x => x.1 ≠ x.2)).inf' h (fun x => hd p x.1 + tl p x.2)
  else 0

/-- `Hab` : `a` first, `b` last. -/
noncomputable def hAB (p : Params) (a b : Op p) : ℝ := hd p a + pt p a + pt p b + tl p b

/-- `low` of the pair `(a, b)`. -/
noncomputable def pairLow (p : Params) (a b : Op p) : ℝ := min (hAB p a b) (hAB p b a)

/-- `high` of the pair `(a, b)`. -/
noncomputable def pairHigh (p : Params) (a b : Op p) : ℝ := max (hAB p a b) (hAB p b a)

/-- Suffix of the stable sort of the machine's operations by head, starting at `a`. -/
noncomputable def hsuf (p : Params) (mm : Fin p.nM) (a : Op p) : Finset (Op p) :=
  (opsOf p mm).filter (fun o => hd p a < hd p o ∨ (hd p o = hd p a ∧ (o = a ∨ lexLt a o)))

/-- Suffix of the stable sort of the machine's operations by tail, starting at `a`. -/
noncomputable def tsuf (p : Params) (mm : Fin p.nM) (a : Op p) : Finset (Op p) :=
  (opsOf p mm).filter (fun o => tl p a < tl p o ∨ (tl p o = tl p a ∧ (o = a ∨ lexLt a o)))

/-- The values over which `best` of machine `mm` is the maximum (together with 0). -/
def bestSet (p : Params) (mm : Fin p.nM) : Set ℝ :=
  {x | x = 0
    ∨ (∃ o ∈ opsOf p mm, x = hd p o + pt p o + tl p o)
    ∨ (∃ a ∈ opsOf p mm, x = dbound p (hsuf p mm a))
    ∨ (∃ a ∈ opsOf p mm, x = dbound p (tsuf p mm a))
    ∨ (∃ hthr tthr : ℝ, (hthr = -1 ∨ ∃ o ∈ opsOf p mm, hd p o = hthr)
        ∧ (tthr = -1 ∨ ∃ o ∈ opsOf p mm, tl p o = tthr)
        ∧ x = dbound p ((opsOf p mm).filter (fun o => hthr ≤ hd p o ∧ tthr ≤ tl p o)))
    ∨ (∃ w ∈ opsOf p mm, x = dbound p ((opsOf p mm).erase w))
    ∨ (∃ a ∈ opsOf p mm, ∃ b ∈ opsOf p mm, ∃ c ∈ opsOf p mm,
        lexLt a b ∧ lexLt b c ∧ x = dbound p {a, b, c})
    ∨ (∃ a ∈ opsOf p mm, ∃ b ∈ opsOf p mm, lexLt a b ∧ x = pairLow p a b)}

/-- `best` of machine `mm` after all updates. -/
noncomputable def bestOf (p : Params) (mm : Fin p.nM) : ℝ := sSup (bestSet p mm)

/-- Python's tuple order on `(p + tail, tail, p)`. -/
def keyLt (p : Params) (a b : Op p) : Prop :=
  pt p a + tl p a < pt p b + tl p b ∨
  (pt p a + tl p a = pt p b + tl p b ∧ (tl p a < tl p b ∨ (tl p a = tl p b ∧ pt p a < pt p b)))

/-- Python's order on `(p + tail, tail)`. -/
def key2Lt (p : Params) (a b : Op p) : Prop :=
  pt p a + tl p a < pt p b + tl p b ∨
  (pt p a + tl p a = pt p b + tl p b ∧ tl p a < tl p b)

/-- The cut: every constraint added by the Python code. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ mm : Fin p.nM, (opsOf p mm).Nonempty →
    ((0 < bestOf p mm → bestOf p mm ≤ v.Cmax) ∧
     (∀ a ∈ opsOf p mm, ∀ b ∈ opsOf p mm, lexLt a b →
        (∀ a' ∈ opsOf p mm, ∀ b' ∈ opsOf p mm, lexLt a' b' → pairLow p a' b' ≤ pairLow p a b) →
        (∀ a' ∈ opsOf p mm, ∀ b' ∈ opsOf p mm, lexLt a' b' →
          (lexLt a' a ∨ (a' = a ∧ lexLt b' b)) → pairLow p a' b' < pairLow p a b) →
        pairLow p a b < pairHigh p a b →
        pairHigh p a b ≤ v.Cmax + (pairHigh p a b - pairLow p a b) *
          (1 - bef p v (if hAB p a b < hAB p b a then b else a)
                       (if hAB p a b < hAB p b a then a else b))) ∧
     ((((opsOf p mm).card : ℝ) * h0f p mm +
        ∑ x ∈ ((opsOf p mm) ×ˢ (opsOf p mm)).filter (fun x => lexLt x.1 x.2),
          min (pt p x.1) (pt p x.2)
        ≤ ∑ o ∈ opsOf p mm, v.S o.1 o.2)) ∧
     (∑ o ∈ opsOf p mm, v.S o.1 o.2 + ∑ o ∈ opsOf p mm, pt p o
        + ((opsOf p mm).card : ℝ) * t0f p mm ≤ ((opsOf p mm).card : ℝ) * v.Cmax)))
  ∧
  (∀ o : Op p,
    (if tl p o = t0f p (p.machines o.1 o.2) ∨ tsf p (p.machines o.1 o.2) ≤ t0f p (p.machines o.1 o.2)
        ∨ (Ctf p (p.machines o.1 o.2)).card ≠ 1 then
      v.S o.1 o.2 + pt p o
        + ∑ u ∈ (opsOf p (p.machines o.1 o.2)).erase o, pt p u * bef p v o u
        + t0f p (p.machines o.1 o.2) ≤ v.Cmax
    else
      ∀ ot ∈ Ctf p (p.machines o.1 o.2),
        v.S o.1 o.2 + pt p o
          + ∑ u ∈ (opsOf p (p.machines o.1 o.2)).erase o, pt p u * bef p v o u
          + t0f p (p.machines o.1 o.2)
          + (tsf p (p.machines o.1 o.2) - t0f p (p.machines o.1 o.2)) * bef p v ot o
          ≤ v.Cmax) ∧
    (if hd p o = h0f p (p.machines o.1 o.2) ∨ hsf p (p.machines o.1 o.2) ≤ h0f p (p.machines o.1 o.2)
        ∨ (Chf p (p.machines o.1 o.2)).card ≠ 1 then
      h0f p (p.machines o.1 o.2)
        + ∑ u ∈ (opsOf p (p.machines o.1 o.2)).erase o, pt p u * bef p v u o ≤ v.S o.1 o.2
    else
      ∀ oh ∈ Chf p (p.machines o.1 o.2),
        h0f p (p.machines o.1 o.2)
          + ∑ u ∈ (opsOf p (p.machines o.1 o.2)).erase o, pt p u * bef p v u o
          + (hsf p (p.machines o.1 o.2) - h0f p (p.machines o.1 o.2)) * bef p v o oh
          ≤ v.S o.1 o.2))
  ∧
  (∀ mm : Fin p.nM, 2 ≤ (opsOf p mm).card →
    (∀ s ∈ opsOf p mm,
      (∀ o ∈ opsOf p mm, o ≠ s → (lexLt o s → keyLt p o s) ∧ (lexLt s o → ¬ keyLt p s o)) →
      (if hd p s = h0f p mm ∨ hsf p mm ≤ h0f p mm ∨ (Chf p mm).card ≠ 1 then
        h0f p mm + ∑ o ∈ (opsOf p mm).erase s, pt p o * bef p v o s + pt p s + tl p s ≤ v.Cmax
      else
        ∀ oh ∈ Chf p mm,
          if oh = s then
            h0f p mm + ∑ o ∈ (opsOf p mm).erase s, pt p o * bef p v o s + pt p s + tl p s ≤ v.Cmax
          else
            h0f p mm + ∑ o ∈ (opsOf p mm).erase s, pt p o * bef p v o s + pt p s + tl p s
              + (hsf p mm - h0f p mm) * bef p v s oh ≤ v.Cmax)) ∧
    (∀ x ∈ opsOf p mm, ∀ u ∈ opsOf p mm, u ≠ x →
      (∀ w ∈ opsOf p mm, w ≠ x → ¬ key2Lt p u w ∧ (lexLt w u → key2Lt p w u)) →
      tl p x < pt p u + tl p u →
      v.S x.1 x.2 + (pt p x + (pt p u + tl p u)) ≤
        v.Cmax + ((pt p u + tl p u) - tl p x) * bef p v u x) ∧
    (∀ x ∈ opsOf p mm, ∀ u ∈ opsOf p mm, u ≠ x →
      (∀ w ∈ opsOf p mm, w ≠ x →
        hd p w + pt p w ≤ hd p u + pt p u ∧
        (lexLt w u → hd p w + pt p w < hd p u + pt p u)) →
      0 < (hd p u + pt p u) - hd p x →
      hd p u + pt p u ≤
        v.S x.1 x.2 + ((hd p u + pt p u) - hd p x) * bef p v x u))

private lemma ptpos (p : Params) (o : Op p) : 0 < pt p o := p.htimes_pos o.1 o.2

private lemma mem_opsOf (p : Params) (mm : Fin p.nM) (u : Op p) :
    u ∈ opsOf p mm ↔ p.machines u.1 u.2 = mm := by simp [opsOf]

private lemma filter_lt_succ' {m : ℕ} (n : ℕ) (hn : n + 1 < m) :
    ((Finset.univ : Finset (Fin m)).filter (fun t => t < (⟨n + 1, hn⟩ : Fin m)))
      = insert (⟨n, by omega⟩ : Fin m)
          ((Finset.univ : Finset (Fin m)).filter (fun t => t < (⟨n, by omega⟩ : Fin m))) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
    Fin.lt_def]
  omega

private lemma filter_gt_succ' {m : ℕ} (k : Fin m) (hk : k.val + 1 < m) :
    ((Finset.univ : Finset (Fin m)).filter (fun t => k < t))
      = insert (⟨k.val + 1, hk⟩ : Fin m)
          ((Finset.univ : Finset (Fin m)).filter (fun t => (⟨k.val + 1, hk⟩ : Fin m) < t)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
    Fin.lt_def]
  omega

private lemma hd_le_S (p : Params) (v : Vars p) (hf : Feasible p v) (o : Op p) :
    hd p o ≤ v.S o.1 o.2 := by
  obtain ⟨j, k⟩ := o
  have key : ∀ (n : ℕ) (hn : n < p.nM), hd p (j, ⟨n, hn⟩) ≤ v.S j ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 : ((Finset.univ : Finset (Fin p.nM)).filter
          (fun t => t < (⟨0, hn⟩ : Fin p.nM))) = ∅ := by
        ext t
        simp [Fin.lt_def]
      unfold hd
      simp only [h0, Finset.sum_empty]
      exact hf.hS_nn j _
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      have hpr := hf.hprec j ⟨n, by omega⟩ hn
      unfold hd at ih' ⊢
      simp only at ih' ⊢
      rw [filter_lt_succ' n hn, Finset.sum_insert (by simp)]
      linarith
  exact key k.val k.isLt

private lemma S_tl_le (p : Params) (v : Vars p) (hf : Feasible p v) (j : Fin p.nJ) :
    ∀ (d : ℕ) (k : Fin p.nM), k.val + d = p.nM - 1 →
      v.S j k + p.times j k + tl p (j, k) ≤ v.Cmax := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hkl : k = last p := by
      apply Fin.ext
      simp only [last]
      omega
    have h0 : ((Finset.univ : Finset (Fin p.nM)).filter (fun t => k < t)) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        Fin.lt_def]
      have := t.isLt
      omega
    unfold tl
    simp only [h0, Finset.sum_empty]
    rw [hkl]
    have := hf.hmakespan j
    linarith
  | succ d ih =>
    intro k hk
    have hk1 : k.val + 1 < p.nM := by omega
    have ih' := ih ⟨k.val + 1, hk1⟩ (by simp only; omega)
    have hpr := hf.hprec j k hk1
    unfold tl at ih' ⊢
    simp only at ih' ⊢
    rw [filter_gt_succ' k hk1, Finset.sum_insert (by simp)]
    linarith

private lemma S_tl (p : Params) (v : Vars p) (hf : Feasible p v) (o : Op p) :
    v.S o.1 o.2 + pt p o + tl p o ≤ v.Cmax :=
  S_tl_le p v hf o.1 (p.nM - 1 - o.2.val) o.2 (by have := o.2.isLt; omega)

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

private lemma disj_ops (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Op p)
    (hsame : p.machines a.1 a.2 = p.machines b.1 b.2) (hne : a ≠ b) :
    v.S a.1 a.2 + pt p a ≤ v.S b.1 b.2 ∨ v.S b.1 b.2 + pt p b ≤ v.S a.1 a.2 := by
  have disj : ∀ (j1 : Fin p.nJ) (k1 : Fin p.nM) (j2 : Fin p.nJ) (k2 : Fin p.nM),
      Pair p j1 k1 j2 k2 →
      v.S j1 k1 + p.times j1 k1 ≤ v.S j2 k2 ∨ v.S j2 k2 + p.times j2 k2 ≤ v.S j1 k1 := by
    intro j1 k1 j2 k2 h
    rcases hf.hy_bin _ _ _ _ h with hy | hy
    · right
      have := hf.hdisj2 _ _ _ _ h
      rw [hy] at this
      simpa using this
    · left
      have := hf.hdisj1 _ _ _ _ h
      rw [hy] at this
      simpa using this
  obtain ⟨j, k⟩ := a
  obtain ⟨j', k'⟩ := b
  simp only at hsame hne ⊢
  unfold pt
  simp only
  rcases lt_trichotomy j j' with h | h | h
  · exact disj _ _ _ _ ⟨Or.inl h, hsame⟩
  · rcases lt_trichotomy k k' with h' | h' | h'
    · exact disj _ _ _ _ ⟨Or.inr ⟨h, h'⟩, hsame⟩
    · exact absurd (by rw [h, h']) hne
    · exact (disj _ _ _ _ ⟨Or.inr ⟨h.symm, h'⟩, hsame.symm⟩).symm
  · exact (disj _ _ _ _ ⟨Or.inl h, hsame.symm⟩).symm

private lemma lexLt_asymm {p : Params} {a b : Op p} (h : lexLt a b) : ¬ lexLt b a := by
  obtain ⟨j, k⟩ := a
  obtain ⟨j', k'⟩ := b
  unfold lexLt at h ⊢
  simp only at h ⊢
  rintro (h' | ⟨h1, h2⟩)
  · rcases h with h | ⟨h1, h2⟩
    · exact lt_asymm h h'
    · exact absurd h' (by rw [h1]; exact lt_irrefl _)
  · rcases h with h | ⟨h1', h2'⟩
    · exact absurd h (by rw [h1]; exact lt_irrefl _)
    · exact lt_asymm h2 h2'

private lemma lexLt_irrefl {p : Params} (a : Op p) : ¬ lexLt a a := by
  intro h
  exact lexLt_asymm h h

private lemma lexLt_total {p : Params} {a b : Op p} (h : a ≠ b) : lexLt a b ∨ lexLt b a := by
  obtain ⟨j, k⟩ := a
  obtain ⟨j', k'⟩ := b
  unfold lexLt
  simp only
  rcases lt_trichotomy j j' with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy k k' with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact absurd (by rw [h1, h2]) h
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · exact Or.inr (Or.inl h1)

private lemma bef_lt (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Op p)
    (hab : lexLt a b) (hm : p.machines a.1 a.2 = p.machines b.1 b.2) :
    (bef p v a b = 1 ∧ bef p v b a = 0 ∧ v.S a.1 a.2 + pt p a ≤ v.S b.1 b.2) ∨
    (bef p v a b = 0 ∧ bef p v b a = 1 ∧ v.S b.1 b.2 + pt p b ≤ v.S a.1 a.2) := by
  have hnl := lexLt_asymm hab
  have hP : Pair p a.1 a.2 b.1 b.2 := ⟨hab, hm⟩
  unfold bef
  rw [if_pos hab, if_neg hnl]
  rcases hf.hy_bin _ _ _ _ hP with hy | hy
  · right
    have := hf.hdisj2 _ _ _ _ hP
    rw [hy] at this
    simp only [Int.cast_zero, mul_zero, add_zero] at this
    rw [hy]
    exact ⟨by simp, by simp, this⟩
  · left
    have := hf.hdisj1 _ _ _ _ hP
    rw [hy] at this
    simp only [Int.cast_one, sub_self, mul_zero, add_zero] at this
    rw [hy]
    exact ⟨by simp, by simp, this⟩

private lemma bef_cases (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Op p) (hne : a ≠ b)
    (hm : p.machines a.1 a.2 = p.machines b.1 b.2) :
    (bef p v a b = 1 ∧ bef p v b a = 0 ∧ v.S a.1 a.2 + pt p a ≤ v.S b.1 b.2) ∨
    (bef p v a b = 0 ∧ bef p v b a = 1 ∧ v.S b.1 b.2 + pt p b ≤ v.S a.1 a.2) := by
  rcases lexLt_total hne with h | h
  · exact bef_lt p v hf a b h hm
  · rcases bef_lt p v hf b a h hm.symm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · right; exact ⟨h2, h1, h3⟩
    · left; exact ⟨h2, h1, h3⟩

private lemma bef_01 (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Op p) (hne : a ≠ b)
    (hm : p.machines a.1 a.2 = p.machines b.1 b.2) : bef p v a b = 0 ∨ bef p v a b = 1 := by
  rcases bef_cases p v hf a b hne hm with ⟨h, _⟩ | ⟨h, _⟩
  · right; exact h
  · left; exact h

private lemma bef_one_le (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Op p) (hne : a ≠ b)
    (hm : p.machines a.1 a.2 = p.machines b.1 b.2) (h : bef p v a b = 1) :
    v.S a.1 a.2 + pt p a ≤ v.S b.1 b.2 := by
  rcases bef_cases p v hf a b hne hm with ⟨_, _, h3⟩ | ⟨h1, _⟩
  · exact h3
  · rw [h1] at h; norm_num at h

private lemma bef_swap (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Op p) (hne : a ≠ b)
    (hm : p.machines a.1 a.2 = p.machines b.1 b.2) : bef p v a b + bef p v b a = 1 := by
  rcases bef_cases p v hf a b hne hm with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1, h2] <;> norm_num

private lemma minD_le {α : Type} (s : Finset α) (f : α → ℝ) (d : ℝ) (u : α) (hu : u ∈ s) :
    minD s f d ≤ f u := by
  unfold minD
  rw [dif_pos ⟨u, hu⟩]
  exact Finset.inf'_le _ hu

private lemma h0_le (p : Params) (mm : Fin p.nM) (u : Op p) (hu : u ∈ opsOf p mm) :
    h0f p mm ≤ hd p u := minD_le _ _ _ u hu

private lemma t0_le (p : Params) (mm : Fin p.nM) (u : Op p) (hu : u ∈ opsOf p mm) :
    t0f p mm ≤ tl p u := minD_le _ _ _ u hu

private lemma hs_le (p : Params) (mm : Fin p.nM) (u : Op p) (hu : u ∈ opsOf p mm)
    (h : h0f p mm < hd p u) : hsf p mm ≤ hd p u :=
  minD_le _ _ _ u (Finset.mem_filter.mpr ⟨hu, h⟩)

private lemma ts_le (p : Params) (mm : Fin p.nM) (u : Op p) (hu : u ∈ opsOf p mm)
    (h : t0f p mm < tl p u) : tsf p mm ≤ tl p u :=
  minD_le _ _ _ u (Finset.mem_filter.mpr ⟨hu, h⟩)

private lemma sum_ind {p : Params} (T : Finset (Op p)) (b : Op p → ℝ)
    (hb : ∀ u ∈ T, b u = 0 ∨ b u = 1) :
    ∑ u ∈ T, pt p u * b u = ∑ u ∈ T.filter (fun u => b u = 1), pt p u := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  rcases hb u hu with h | h
  · simp [h]
  · simp [h]

private lemma succ_gen (p : Params) (v : Vars p) (hf : Feasible p v) (mm : Fin p.nM) (o : Op p)
    (ho : o ∈ opsOf p mm) (c : ℝ)
    (hc : ∀ u ∈ opsOf p mm, u = o ∨ bef p v o u = 1 → c ≤ tl p u) :
    v.S o.1 o.2 + pt p o + ∑ u ∈ (opsOf p mm).erase o, pt p u * bef p v o u + c ≤ v.Cmax := by
  have hmem := mem_opsOf p mm
  have hmo := (hmem o).mp ho
  set A := ((opsOf p mm).erase o).filter (fun u => bef p v o u = 1) with hA
  have hsum : ∑ u ∈ (opsOf p mm).erase o, pt p u * bef p v o u = ∑ u ∈ A, pt p u := by
    apply sum_ind
    intro u hu
    have hu' := Finset.mem_erase.mp hu
    exact bef_01 p v hf o u (Ne.symm hu'.1) (by rw [hmo, (hmem u).mp hu'.2])
  have hoA : o ∉ A := by simp [hA]
  have hAmem : ∀ u ∈ A, u ∈ opsOf p mm ∧ u ≠ o ∧ bef p v o u = 1 := by
    intro u hu
    have := Finset.mem_filter.mp hu
    have h2 := Finset.mem_erase.mp this.1
    exact ⟨h2.2, h2.1, this.2⟩
  have hbefle : ∀ u ∈ A, v.S o.1 o.2 + pt p o ≤ v.S u.1 u.2 := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := hAmem u hu
    exact bef_one_le p v hf o u (Ne.symm h2) (by rw [hmo, (hmem u).mp h1]) h3
  have key := intervals (fun u : Op p => v.S u.1 u.2) (fun u => pt p u) (fun u => ptpos p u)
    (v.S o.1 o.2) (insert o A).card (insert o A) rfl (v.Cmax - c)
    (by
      have h1 := hc o ho (Or.inl rfl)
      have h2 := S_tl p v hf o
      have h3 := ptpos p o
      linarith)
    (by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · have h1 := hc u ho (Or.inl rfl)
        have h2 := S_tl p v hf u
        exact ⟨le_refl _, by linarith⟩
      · obtain ⟨h1, h2, h3⟩ := hAmem u hu
        have h4 := hc u h1 (Or.inr h3)
        have h5 := S_tl p v hf u
        have h6 := hbefle u hu
        have h7 := ptpos p o
        exact ⟨by linarith, by linarith⟩)
    (by
      intro u hu u' hu' hne
      have hm1 : ∀ w ∈ insert o A, p.machines w.1 w.2 = mm := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hmo
        · exact (hmem w).mp (hAmem w hw).1
      exact disj_ops p v hf u u' (by rw [hm1 u hu, hm1 u' hu']) hne)
  rw [Finset.sum_insert hoA] at key
  rw [hsum]
  linarith

private lemma pred_gen (p : Params) (v : Vars p) (hf : Feasible p v) (mm : Fin p.nM) (o : Op p)
    (ho : o ∈ opsOf p mm) (L : ℝ)
    (hc : ∀ u ∈ opsOf p mm, u = o ∨ bef p v u o = 1 → L ≤ hd p u) :
    L + ∑ u ∈ (opsOf p mm).erase o, pt p u * bef p v u o ≤ v.S o.1 o.2 := by
  have hmem := mem_opsOf p mm
  have hmo := (hmem o).mp ho
  set B := ((opsOf p mm).erase o).filter (fun u => bef p v u o = 1) with hB
  have hsum : ∑ u ∈ (opsOf p mm).erase o, pt p u * bef p v u o = ∑ u ∈ B, pt p u := by
    apply sum_ind
    intro u hu
    have hu' := Finset.mem_erase.mp hu
    exact bef_01 p v hf u o hu'.1 (by rw [hmo, (hmem u).mp hu'.2])
  have hoB : o ∉ B := by simp [hB]
  have hBmem : ∀ u ∈ B, u ∈ opsOf p mm ∧ u ≠ o ∧ bef p v u o = 1 := by
    intro u hu
    have := Finset.mem_filter.mp hu
    have h2 := Finset.mem_erase.mp this.1
    exact ⟨h2.2, h2.1, this.2⟩
  have hbefle : ∀ u ∈ B, v.S u.1 u.2 + pt p u ≤ v.S o.1 o.2 := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := hBmem u hu
    exact bef_one_le p v hf u o h2 (by rw [hmo, (hmem u).mp h1]) h3
  have key := intervals (fun u : Op p => v.S u.1 u.2) (fun u => pt p u) (fun u => ptpos p u)
    L (insert o B).card (insert o B) rfl (v.S o.1 o.2 + pt p o)
    (by
      have h1 := hc o ho (Or.inl rfl)
      have h2 := hd_le_S p v hf o
      have h3 := ptpos p o
      linarith)
    (by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · have h1 := hc u ho (Or.inl rfl)
        have h2 := hd_le_S p v hf u
        exact ⟨by linarith, le_refl _⟩
      · obtain ⟨h1, h2, h3⟩ := hBmem u hu
        have h4 := hc u h1 (Or.inr h3)
        have h5 := hd_le_S p v hf u
        have h6 := hbefle u hu
        have h7 := ptpos p o
        exact ⟨by linarith, by linarith⟩)
    (by
      intro u hu u' hu' hne
      have hm1 : ∀ w ∈ insert o B, p.machines w.1 w.2 = mm := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hmo
        · exact (hmem w).mp (hBmem w hw).1
      exact disj_ops p v hf u u' (by rw [hm1 u hu, hm1 u' hu']) hne)
  rw [Finset.sum_insert hoB] at key
  rw [hsum]
  linarith

/-- `dbound` of any set of operations of one machine is at most `Cmax`. -/
private lemma dbound_le (p : Params) (v : Vars p) (hf : Feasible p v) (mm : Fin p.nM)
    (Q : Finset (Op p)) (hQ : Q ⊆ opsOf p mm) : dbound p Q ≤ v.Cmax := by
  have hmem := mem_opsOf p mm
  unfold dbound
  by_cases h1 : Q.card = 1
  · rw [if_pos h1]
    obtain ⟨o, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton]
    have := hd_le_S p v hf o
    have := S_tl p v hf o
    linarith
  · rw [if_neg h1]
    by_cases h2 : ((Q ×ˢ Q).filter (fun x => x.1 ≠ x.2)).Nonempty
    · rw [dif_pos h2]
      obtain ⟨x, hx⟩ := h2
      have hx' := Finset.mem_filter.mp hx
      have hx1 := (Finset.mem_product.mp hx'.1).1
      have hx2 := (Finset.mem_product.mp hx'.1).2
      have hxne := hx'.2
      have hne : Q.Nonempty := ⟨x.1, hx1⟩
      obtain ⟨f, hfQ, hfmin⟩ := Finset.exists_min_image Q (fun u : Op p => v.S u.1 u.2) hne
      obtain ⟨l, hlQ, hlmax⟩ := Finset.exists_max_image Q
        (fun u : Op p => v.S u.1 u.2 + pt p u) hne
      have hmq : ∀ w ∈ Q, p.machines w.1 w.2 = mm := fun w hw => (hmem w).mp (hQ hw)
      have hfl : f ≠ l := by
        intro hfl
        subst hfl
        obtain ⟨g, hgQ, hgf⟩ : ∃ g ∈ Q, g ≠ f := by
          by_cases h : x.1 = f
          · exact ⟨x.2, hx2, by intro h'; exact hxne (by rw [h, h'])⟩
          · exact ⟨x.1, hx1, h⟩
        have h3 := hfmin g hgQ
        have h4 := hlmax g hgQ
        simp only at h3 h4
        have h5 := ptpos p g
        have h6 := ptpos p f
        rcases disj_ops p v hf f g (by rw [hmq f hfQ, hmq g hgQ]) (Ne.symm hgf) with h | h <;>
          linarith
      have hmin' : Finset.inf' ((Q ×ˢ Q).filter (fun x => x.1 ≠ x.2)) ⟨x, hx⟩
          (fun x => hd p x.1 + tl p x.2) ≤ hd p f + tl p l :=
        Finset.inf'_le (fun x : Op p × Op p => hd p x.1 + tl p x.2) (b := (f, l))
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hfQ, hlQ⟩, hfl⟩)
      have key := intervals (fun u : Op p => v.S u.1 u.2) (fun u => pt p u)
        (fun u => ptpos p u) (v.S f.1 f.2) Q.card Q rfl (v.S l.1 l.2 + pt p l)
        (by
          have := hfmin l hlQ
          have := ptpos p l
          simp only at *
          linarith)
        (by
          intro u hu
          have := hfmin u hu
          have := hlmax u hu
          simp only at *
          exact ⟨by linarith, by linarith⟩)
        (fun u hu u' hu' hne => disj_ops p v hf u u' (by rw [hmq u hu, hmq u' hu']) hne)
      have h7 := hd_le_S p v hf f
      have h8 := S_tl p v hf l
      have : hd p f + tl p l + ∑ o ∈ Q, pt p o ≤ v.Cmax := by linarith
      linarith
    · rw [dif_neg h2]
      exact hf.hCmax_nn

private lemma hAB_le (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Op p)
    (h : v.S a.1 a.2 + pt p a ≤ v.S b.1 b.2) : hAB p a b ≤ v.Cmax := by
  unfold hAB
  have := hd_le_S p v hf a
  have := S_tl p v hf b
  linarith

private lemma pairLow_le (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Op p)
    (hne : a ≠ b) (hm : p.machines a.1 a.2 = p.machines b.1 b.2) : pairLow p a b ≤ v.Cmax := by
  unfold pairLow
  rcases bef_cases p v hf a b hne hm with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact le_trans (min_le_left _ _) (hAB_le p v hf a b h)
  · exact le_trans (min_le_right _ _) (hAB_le p v hf b a h)

private lemma bestOf_le (p : Params) (v : Vars p) (hf : Feasible p v) (mm : Fin p.nM) :
    bestOf p mm ≤ v.Cmax := by
  have hmem := mem_opsOf p mm
  unfold bestOf
  apply csSup_le (⟨0, Or.inl rfl⟩ : (bestSet p mm).Nonempty)
  intro x hx
  rcases hx with rfl | ⟨o, ho, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨ht, tt, _, _, rfl⟩ |
    ⟨w, hw, rfl⟩ | ⟨a, ha, b, hb, c, hc, hab, hbc, rfl⟩ | ⟨a, ha, b, hb, hab, rfl⟩
  · exact hf.hCmax_nn
  · have := hd_le_S p v hf o
    have := S_tl p v hf o
    linarith
  · exact dbound_le p v hf mm _ (Finset.filter_subset _ _)
  · exact dbound_le p v hf mm _ (Finset.filter_subset _ _)
  · exact dbound_le p v hf mm _ (Finset.filter_subset _ _)
  · exact dbound_le p v hf mm _ (Finset.erase_subset _ _)
  · apply dbound_le p v hf mm
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · refine pairLow_le p v hf a b ?_ (by rw [(hmem a).mp ha, (hmem b).mp hb])
    intro h
    subst h
    exact lexLt_irrefl _ hab

private lemma pairs_sum {p : Params} (T : Finset (Op p)) (g m : Op p → Op p → ℝ)
    (hg : ∀ a ∈ T, ∀ b ∈ T, lexLt a b → m a b ≤ g a b + g b a) :
    ∑ x ∈ (T ×ˢ T).filter (fun x => lexLt x.1 x.2), m x.1 x.2 ≤
      ∑ o ∈ T, ∑ u ∈ T.erase o, g u o := by
  have h1 : ∑ x ∈ (T ×ˢ T).filter (fun x => lexLt x.1 x.2), m x.1 x.2
      = ∑ a ∈ T, ∑ b ∈ T, if lexLt a b then m a b else 0 := by
    rw [Finset.sum_filter, Finset.sum_product]
  have h2 : ∀ o ∈ T, ∑ u ∈ T.erase o, g u o = ∑ u ∈ T, if u ≠ o then g u o else 0 := by
    intro o _
    rw [← Finset.sum_filter, Finset.filter_ne']
  have h3 : ∀ o u : Op p, (if u ≠ o then g u o else 0)
      = (if lexLt u o then g u o else 0) + (if lexLt o u then g u o else 0) := by
    intro o u
    by_cases h : u = o
    · subst h
      simp [lexLt_irrefl]
    · rcases lexLt_total h with h' | h'
      · simp [h, h', lexLt_asymm h']
      · simp [h, h', lexLt_asymm h']
  rw [h1]
  calc ∑ a ∈ T, ∑ b ∈ T, (if lexLt a b then m a b else 0)
      = ∑ o ∈ T, ∑ u ∈ T, (if lexLt u o then m u o else 0) := Finset.sum_comm
    _ ≤ ∑ o ∈ T, ∑ u ∈ T, ((if lexLt u o then g u o else 0) + (if lexLt u o then g o u else 0)) := by
        apply Finset.sum_le_sum
        intro o ho
        apply Finset.sum_le_sum
        intro u hu
        by_cases h : lexLt u o
        · simp only [if_pos h]
          exact hg u hu o ho h
        · simp [h]
    _ = ∑ o ∈ T, ∑ u ∈ T, (if lexLt u o then g u o else 0)
          + ∑ o ∈ T, ∑ u ∈ T, (if lexLt u o then g o u else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ o ∈ T, ∑ u ∈ T, (if lexLt u o then g u o else 0)
          + ∑ o ∈ T, ∑ u ∈ T, (if lexLt o u then g u o else 0) := by
        congr 1
        exact Finset.sum_comm
    _ = ∑ o ∈ T, ∑ u ∈ T, (if u ≠ o then g u o else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro o _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u _
        exact (h3 o u).symm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro o ho
        exact (h2 o ho).symm

private lemma cut_valid_aux : formulation.ValidCut Cut := by
  intro p v hf
  have hf : Feasible p v := hf
  have hmem := mem_opsOf p
  refine ⟨?_, ?_, ?_⟩
  · intro mm hne
    refine ⟨fun _ => bestOf_le p v hf mm, ?_, ?_, ?_⟩
    · -- cross pair
      intro a ha b hb hab _ _ hlt
      have hne' : a ≠ b := by
        intro h; subst h; exact lexLt_irrefl _ hab
      have hm : p.machines a.1 a.2 = p.machines b.1 b.2 := by
        rw [(hmem mm a).mp ha, (hmem mm b).mp hb]
      have hl : pairLow p a b = min (hAB p a b) (hAB p b a) := rfl
      have hh : pairHigh p a b = max (hAB p a b) (hAB p b a) := rfl
      rcases bef_cases p v hf a b hne' hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have hA := hAB_le p v hf a b h3
        by_cases hc : hAB p a b < hAB p b a
        · simp only [if_pos hc, h2]
          rw [hl, hh, min_eq_left hc.le, max_eq_right hc.le]
          linarith
        · simp only [if_neg hc, h1]
          rw [hh, max_eq_left (not_lt.mp hc)]
          linarith
      · have hB := hAB_le p v hf b a h3
        by_cases hc : hAB p a b < hAB p b a
        · simp only [if_pos hc, h2]
          rw [hh, max_eq_right hc.le]
          linarith
        · simp only [if_neg hc, h1]
          rw [hl, hh, min_eq_right (not_lt.mp hc), max_eq_left (not_lt.mp hc)]
          linarith
    · -- sumS
      have hpred : ∀ o ∈ opsOf p mm,
          h0f p mm + ∑ u ∈ (opsOf p mm).erase o, pt p u * bef p v u o ≤ v.S o.1 o.2 := by
        intro o ho
        exact pred_gen p v hf mm o ho _ (fun u hu _ => h0_le p mm u hu)
      have hps := pairs_sum (opsOf p mm) (fun u o => pt p u * bef p v u o)
        (fun a b => min (pt p a) (pt p b))
        (by
          intro a ha b hb hab
          have hne' : a ≠ b := by
            intro h; subst h; exact lexLt_irrefl _ hab
          have hm : p.machines a.1 a.2 = p.machines b.1 b.2 := by
            rw [(hmem mm a).mp ha, (hmem mm b).mp hb]
          have hs := bef_swap p v hf a b hne' hm
          rcases bef_01 p v hf a b hne' hm with h | h
          · have : bef p v b a = 1 := by linarith
            simp only [h, this]
            have := min_le_right (pt p a) (pt p b)
            linarith
          · have : bef p v b a = 0 := by linarith
            simp only [h, this]
            have := min_le_left (pt p a) (pt p b)
            linarith)
      have hsum := Finset.sum_le_sum hpred
      rw [Finset.sum_add_distrib] at hsum
      simp only [Finset.sum_const, nsmul_eq_mul] at hsum
      linarith
    · -- sumC
      have : ∀ o ∈ opsOf p mm, v.S o.1 o.2 + pt p o + t0f p mm ≤ v.Cmax := by
        intro o ho
        have := S_tl p v hf o
        have := t0_le p mm o ho
        linarith
      have hsum := Finset.sum_le_sum this
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
      simp only [Finset.sum_const, nsmul_eq_mul] at hsum
      linarith
  · intro o
    set mm := p.machines o.1 o.2 with hmm
    have ho : o ∈ opsOf p mm := (hmem mm o).mpr rfl
    refine ⟨?_, ?_⟩
    · by_cases hcond : tl p o = t0f p mm ∨ tsf p mm ≤ t0f p mm ∨ (Ctf p mm).card ≠ 1
      · rw [if_pos hcond]
        exact succ_gen p v hf mm o ho _ (fun u hu _ => t0_le p mm u hu)
      · rw [if_neg hcond]
        push_neg at hcond
        obtain ⟨hc1, hc2, hc3⟩ := hcond
        intro ot hot
        have hotm := Finset.mem_filter.mp hot
        have hne' : ot ≠ o := by
          intro h; subst h; exact hc1 hotm.2
        have hm : p.machines ot.1 ot.2 = p.machines o.1 o.2 := by
          rw [(hmem mm ot).mp hotm.1]
        rcases bef_01 p v hf ot o hne' hm with h | h
        · rw [h, mul_zero, add_zero]
          exact succ_gen p v hf mm o ho _ (fun u hu _ => t0_le p mm u hu)
        · have := succ_gen p v hf mm o ho (tsf p mm) (by
            intro u hu hu'
            apply ts_le p mm u hu
            rcases hu' with rfl | hu'
            · exact lt_of_le_of_ne (t0_le p mm u hu) (Ne.symm hc1)
            · have hs := bef_swap p v hf ot o hne' hm
              have hne2 : u ≠ ot := by
                intro h'
                subst h'
                have := bef_swap p v hf o u (Ne.symm hne') hm.symm
                rw [h] at hs
                linarith
              apply lt_of_le_of_ne (t0_le p mm u hu)
              intro h5
              apply hne2
              have hCt : u ∈ Ctf p mm := Finset.mem_filter.mpr ⟨hu, h5.symm⟩
              exact Finset.card_le_one.mp hc3.le u hCt ot hot)
          rw [h]
          linarith
    · by_cases hcond : hd p o = h0f p mm ∨ hsf p mm ≤ h0f p mm ∨ (Chf p mm).card ≠ 1
      · rw [if_pos hcond]
        exact pred_gen p v hf mm o ho _ (fun u hu _ => h0_le p mm u hu)
      · rw [if_neg hcond]
        push_neg at hcond
        obtain ⟨hc1, hc2, hc3⟩ := hcond
        intro oh hoh
        have hohm := Finset.mem_filter.mp hoh
        have hne' : o ≠ oh := by
          intro h; subst h; exact hc1 hohm.2
        have hm : p.machines o.1 o.2 = p.machines oh.1 oh.2 := by
          rw [(hmem mm oh).mp hohm.1]
        rcases bef_01 p v hf o oh hne' hm with h | h
        · rw [h, mul_zero, add_zero]
          exact pred_gen p v hf mm o ho _ (fun u hu _ => h0_le p mm u hu)
        · have := pred_gen p v hf mm o ho (hsf p mm) (by
            intro u hu hu'
            apply hs_le p mm u hu
            rcases hu' with rfl | hu'
            · exact lt_of_le_of_ne (h0_le p mm u hu) (Ne.symm hc1)
            · have hs := bef_swap p v hf o oh hne' hm
              have hne2 : u ≠ oh := by
                intro h'
                subst h'
                rw [h] at hs
                linarith
              apply lt_of_le_of_ne (h0_le p mm u hu)
              intro h5
              apply hne2
              have hCh : u ∈ Chf p mm := Finset.mem_filter.mpr ⟨hu, h5.symm⟩
              exact Finset.card_le_one.mp hc3.le u hCh oh hoh)
          rw [h]
          linarith
  · intro mm _
    refine ⟨?_, ?_, ?_⟩
    · intro s hs _
      have hSs := S_tl p v hf s
      by_cases hcond : hd p s = h0f p mm ∨ hsf p mm ≤ h0f p mm ∨ (Chf p mm).card ≠ 1
      · rw [if_pos hcond]
        have := pred_gen p v hf mm s hs _ (fun u hu _ => h0_le p mm u hu)
        linarith
      · rw [if_neg hcond]
        push_neg at hcond
        obtain ⟨hc1, hc2, hc3⟩ := hcond
        intro oh hoh
        have hohm := Finset.mem_filter.mp hoh
        by_cases hsoh : oh = s
        · rw [if_pos hsoh]
          have := pred_gen p v hf mm s hs _ (fun u hu _ => h0_le p mm u hu)
          linarith
        · rw [if_neg hsoh]
          have hne' : s ≠ oh := Ne.symm hsoh
          have hm : p.machines s.1 s.2 = p.machines oh.1 oh.2 := by
            rw [(hmem mm s).mp hs, (hmem mm oh).mp hohm.1]
          rcases bef_01 p v hf s oh hne' hm with h | h
          · rw [h, mul_zero, add_zero]
            have := pred_gen p v hf mm s hs _ (fun u hu _ => h0_le p mm u hu)
            linarith
          · have := pred_gen p v hf mm s hs (hsf p mm) (by
              intro u hu hu'
              apply hs_le p mm u hu
              rcases hu' with rfl | hu'
              · exact lt_of_le_of_ne (h0_le p mm u hu) (Ne.symm hc1)
              · have hsw := bef_swap p v hf s oh hne' hm
                have hne2 : u ≠ oh := by
                  intro h'
                  subst h'
                  rw [h] at hsw
                  linarith
                apply lt_of_le_of_ne (h0_le p mm u hu)
                intro h5
                apply hne2
                have hCh : u ∈ Chf p mm := Finset.mem_filter.mpr ⟨hu, h5.symm⟩
                exact Finset.card_le_one.mp hc3.le u hCh oh hoh)
            rw [h]
            linarith
    · intro x hx u hu hux _ hlt
      have hm : p.machines u.1 u.2 = p.machines x.1 x.2 := by
        rw [(hmem mm u).mp hu, (hmem mm x).mp hx]
      have hSx := S_tl p v hf x
      have hSu := S_tl p v hf u
      rcases bef_cases p v hf u x hux hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [h1]
        linarith
      · rw [h1]
        linarith
    · intro x hx u hu hux _ hlt
      have hm : p.machines x.1 x.2 = p.machines u.1 u.2 := by
        rw [(hmem mm u).mp hu, (hmem mm x).mp hx]
      have hHx := hd_le_S p v hf x
      have hHu := hd_le_S p v hf u
      rcases bef_cases p v hf x u (Ne.symm hux) hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [h1]
        linarith
      · rw [h1]
        linarith

theorem cut_valid : formulation.ValidCut Cut :=
  fun p x hx => cut_valid_aux p x hx
