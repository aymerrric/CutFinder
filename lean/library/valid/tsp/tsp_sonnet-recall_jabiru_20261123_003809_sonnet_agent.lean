/- LIBRARY LABELS
name:       tsp_sonnet-recall_jabiru_20261123_003809_sonnet_agent
claim:      valid
problem:    tsp
python:     tsp_sonnet-recall_jabiru_20261123_003809_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       These are generalized subtour elimination constraints (Dantzig-Fulkerson-Johnson, x(S) <= |S|-1) on "Prim-grown" clusters, not on nearest-neighbour balls. For each city i, a cluster grows by repeatedly adding the city closest to the current set, which gives nested sets of sizes 3 to 12. A Hamiltonian cycle uses at most |S|-1 arcs inside any proper subset S, so no tour is removed for any data. The ...
families:   subtour on node sets
labels:     subtour elimination on node sets; generalized subtour elimination constraints (GSEC) x(S) <= |S|-1; Prim-grown cluster cuts on nearest-neighbor clusters of size 3 to 12
techniques: Prim-grown cluster has at most k+1 cities and is nonempty; proper nonempty subset since cluster size is below n; row and column sums of binaries over a subset are at most 1 from degree constraints; if arc sum in S exceeds |S|-1 then every node in S has exactly one outgoing arc inside S; sum of binaries equal to 1 has one nonzero term, giving a successor in the set; set closed under successors and avoiding the depot is impossible by MTZ; MTZ positions strictly increase along arcs, so the max-position node in a closed set gives a contradiction; complement argument when depot is in S: complement is closed under successors via in-degree equality
summary:    The cut says that for each Prim-grown cluster of size 3 to 12 (when n >= 14), the number of arcs used inside the cluster is at most its cardinality minus one. The proof shows the cluster is a nonempty proper subset, then proves the general subtour elimination inequality by contradiction: a violation forces every node in S (or in its complement if the depot is in S) to have a successor within the set, and an MTZ argument at the node of maximal position rules this out.
lines:      125 (proof part 94)
prover:     sonnet agent   source: tsp_sonnet-recall_jabiru_20261123_003809_sonnet_agent   added: 2026-12-06
lemmas:
  def Cut (p : Params) (v : Vars p) : Prop
  lemma card_grow (p : Params) (i : Fin p.n) (k : ℕ) : (primGrow p i k).card ≤ k + 1
  lemma ne_closed (p : Params) (v : Vars p) (h : Feasible p v) (T : Finset (Fin p.n))
  lemma sec (p : Params) (v : Vars p) (h : Feasible p v) (S : Finset (Fin p.n))
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

open Classical in
/-- Prim distance from the set S to city j: min over s in S of c s j + c j s (0 if S is empty). -/
noncomputable def primDist (p : Params) (S : Finset (Fin p.n)) (j : Fin p.n) : ℝ :=
  if h : S.Nonempty then S.inf' h (fun s => p.c s j + p.c j s) else 0

open Classical in
/-- Next city added to S: the one outside S with the smallest Prim distance, smallest index on ties. -/
noncomputable def primNext (p : Params) (S : Finset (Fin p.n)) : Fin p.n :=
  let M := (Finset.univ \ S).filter
    (fun j => ∀ k ∈ (Finset.univ \ S), primDist p S j ≤ primDist p S k)
  if h : M.Nonempty then M.min' h else depot p

/-- The Prim-grown cluster from city index i after k additions (it has k+1 cities). -/
noncomputable def primGrow (p : Params) (i : Fin p.n) : ℕ → Finset (Fin p.n)
  | 0 => {i}
  | k + 1 => insert (primNext p (primGrow p i k)) (primGrow p i k)

/-- Subtour elimination cuts x(S) ≤ |S| - 1 on the Prim-grown clusters of sizes 3 to 12, when n ≥ 14. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  14 ≤ p.n →
    ∀ i : Fin p.n, ∀ k : ℕ, 2 ≤ k → k ≤ 11 →
      (∑ a ∈ primGrow p i k, ∑ b ∈ primGrow p i k, (if a ≠ b then v.x a b else 0))
        ≤ ((primGrow p i k).card : ℤ) - 1

private lemma card_grow (p : Params) (i : Fin p.n) (k : ℕ) : (primGrow p i k).card ≤ k + 1 := by
  induction k with
  | zero => simp [primGrow]
  | succ k ih =>
    simp only [primGrow]
    exact (Finset.card_insert_le _ _).trans (by omega)

private lemma ne_closed (p : Params) (v : Vars p) (h : Feasible p v) (T : Finset (Fin p.n))
    (hne : T.Nonempty) (hd : depot p ∉ T) (hc : ∀ a ∈ T, ∃ b ∈ T, v.x a b = 1) : False := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image T v.u hne
  obtain ⟨b, hb, hab⟩ := hc a ha
  have hne' : a ≠ b := by
    rintro rfl
    have := h.hx_self a
    omega
  have h1 := h.hmtz a b (fun e => hd (e ▸ ha)) (fun e => hd (e ▸ hb)) hne'
  have h2 := hmax b hb
  rw [hab] at h1
  have hn : (0:ℤ) ≤ p.n := by positivity
  linarith

private lemma sec (p : Params) (v : Vars p) (h : Feasible p v) (S : Finset (Fin p.n))
    (hne : S.Nonempty) (hS : S ≠ Finset.univ) :
    (∑ a ∈ S, ∑ b ∈ S, (if a ≠ b then v.x a b else 0)) ≤ (S.card : ℤ) - 1 := by
  have hnn : ∀ a b, 0 ≤ v.x a b := fun a b => by rcases h.hx_bin a b with e | e <;> omega
  have hite : ∀ a b, (if a ≠ b then v.x a b else 0) = v.x a b := by
    intro a b
    by_cases e : a = b
    · subst e; simp [h.hx_self]
    · simp [e]
  simp only [hite]
  by_contra hcon
  push_neg at hcon
  have hrow : ∀ a, ∑ b ∈ S, v.x a b ≤ 1 := fun a => by
    rw [← h.hout a]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hnn _ _)
  have hcol : ∀ b, ∑ a ∈ S, v.x a b ≤ 1 := fun b => by
    rw [← h.hin b]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hnn _ _)
  have hrow1 : ∀ a ∈ S, ∑ b ∈ S, v.x a b = 1 := by
    have hle : ∑ a ∈ S, ∑ b ∈ S, v.x a b ≤ ∑ a ∈ S, (1:ℤ) := Finset.sum_le_sum (fun a _ => hrow a)
    simp at hle
    have heq : ∑ a ∈ S, ∑ b ∈ S, v.x a b = ∑ a ∈ S, (1:ℤ) := by simp; omega
    exact (Finset.sum_eq_sum_iff_of_le (fun a _ => hrow a)).1 heq
  have hcol1 : ∀ b ∈ S, ∑ a ∈ S, v.x a b = 1 := by
    have hle : ∑ b ∈ S, ∑ a ∈ S, v.x a b ≤ ∑ b ∈ S, (1:ℤ) := Finset.sum_le_sum (fun a _ => hcol a)
    simp at hle
    have hsc : ∑ b ∈ S, ∑ a ∈ S, v.x a b = ∑ a ∈ S, ∑ b ∈ S, v.x a b :=
      Finset.sum_comm
    have heq : ∑ b ∈ S, ∑ a ∈ S, v.x a b = ∑ b ∈ S, (1:ℤ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hle ⊢
      omega
    exact (Finset.sum_eq_sum_iff_of_le (fun a _ => hcol a)).1 heq
  have hex : ∀ (T : Finset (Fin p.n)) (a : Fin p.n), ∑ b ∈ T, v.x a b = 1 → ∃ b ∈ T, v.x a b = 1 := by
    intro T a hT
    obtain ⟨b, hb, hb0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := T) (f := fun b => v.x a b)
      (by rw [hT]; norm_num)
    exact ⟨b, hb, by rcases h.hx_bin a b with e | e <;> simp_all⟩
  by_cases hd : depot p ∈ S
  · apply ne_closed p v h Sᶜ
    · rw [Finset.nonempty_iff_ne_empty]
      intro e
      exact hS (by simpa using e)
    · simpa using hd
    · intro a ha
      obtain ⟨b, -, hb⟩ := hex Finset.univ a (by simpa using h.hout a)
      refine ⟨b, ?_, hb⟩
      by_contra hbc
      have hbS' : b ∈ S := by simpa using hbc
      have h1 := hcol1 b hbS'
      have h2 : v.x a b ≤ ∑ a' ∈ Sᶜ, v.x a' b :=
        Finset.single_le_sum (f := fun a' => v.x a' b) (fun _ _ => hnn _ _) ha
      have h3 := Finset.sum_add_sum_compl S (fun a' => v.x a' b)
      have h4 := h.hin b
      omega
  · exact ne_closed p v h S hne hd (fun a ha => hex S a (hrow1 a ha))

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h hn i k hk2 hk11
  have hc := card_grow p i k
  have hne : (primGrow p i k).Nonempty := by
    clear hk2 hk11 hc
    induction k with
    | zero => simp [primGrow]
    | succ k ih => simp only [primGrow]; exact Finset.insert_nonempty _ _
  have hS : primGrow p i k ≠ Finset.univ := by
    intro e
    have := Finset.card_univ (α := Fin p.n)
    rw [← e] at this
    simp at this
    omega
  exact sec p v h _ hne hS

end EvoCut.Tsp.CutProof
