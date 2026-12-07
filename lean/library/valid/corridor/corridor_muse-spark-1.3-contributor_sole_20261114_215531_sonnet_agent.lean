/- LIBRARY LABELS
name:       corridor_muse-spark-1.3-contributor_sole_20261114_215531_sonnet_agent
claim:      valid
problem:    corridor
python:     corridor_muse-spark-1.3-contributor_sole_20261114_215531_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       Crossover keeping the safe sparse core of both parents: max-over-reserves cheapest-path fixing from Parent 2 (any feasible connected set containing v contains an r-v path for every reserve r, so with non-negative costs its node-cost lower-bounds the budget, hence max exceeding budget fixes x[v]=0), per-arc flow-out f[i,j]<=n*x[i] from Parent 2 (integer flow into an unbought node is 0 so outflow is...
families:   neighbour and ring covering; hop-distance count bound; budget bound or fixing; flow linking
labels:     reserve neighbour covering (connected-subgraph neighbour inequality); global hop-distance lower bound on node count (y >= Lmax); unreachable-cell fixing x_w = 0 by cheapest-path budget; flow-out linking f_a <= n * x_tail; inner-ring (distance-2 shell) covering inequality; cheapest-count cardinality bound y <= Ucnt
techniques: every bought cell is connected to the root through bought adjacent cells (flow balance on a bought component not containing the root gives a contradiction); flow out of an unbought tail is zero, so f <= n*x_tail via flow conservation and arc capacity; a connected bought set containing two distinct reserves gives each reserve a bought neighbour; intermediate-value argument: along a bought path hop distances take every value, so the bought count is at least hd+1; y equals the number of bought cells (source flow equals sum of binaries); a bought cell on a bought walk from a reserve yields a simple path (bypass) whose node costs sum to at most the budget, so an expensive-to-reach cell is not bought; a connected set leaving a node set must cross to a bought cell outside via a boundary edge (first-exit lemma on reflexive-transitive closure); sum of costs of a distinct-node list is bounded by the sum over the bought set when costs are nonnegative
summary:    The cut bundles valid inequalities for a connected-subgraph budgeted MILP with reserve cells and a root: reserve-neighbour covering, hop-distance lower bounds on the bought count y, fixing unreachable cells to zero, flow-out linking, ring/layer covers, a cheapest-count cap on y, and a density knapsack cover. The proof first establishes that bought cells form a connected set containing the root (via flow balance on a root-free component), then derives each family from connectivity, path/hop-distance arguments (intermediate values, simple-path bypass with the budget), and the identity y = number
lines:      816 (proof part 674)
prover:     sonnet agent   source: corridor_muse-spark-1.3-contributor_sole_20261114_215531_sonnet_agent   added: 2026-12-01
lemmas:
  def adjR (p : Params) (a b : Fin p.n) : Prop
  def walkLen (p : Params) : ℕ → Fin p.n → Fin p.n → Prop
  def NonNeg (p : Params) : Prop := ∀ i, -(1e-9 : ℝ) ≤ p.cost i
  def Unr (p : Params) (w : Fin p.n) : Prop
  def ringSkip (p : Params) (c : Fin p.n) : Prop
  lemma adjR_symm' {p : Params} {a b : Fin p.n} (h : adjR p a b) : adjR p b a
  lemma arc_adj (p : Params) (a : Arc p) : adjR p (tail p a) (head p a)
  lemma walkLen_snoc {p : Params} : ∀ (k : ℕ) {a b c : Fin p.n},
  lemma hd_spec {p : Params} {c w : Fin p.n} (h : ∃ k, walkLen p k c w)
  lemma hd_succ {p : Params} {c w w' : Fin p.n} (h : ∃ k, walkLen p k c w)
  lemma hd_self {p : Params} (c : Fin p.n) : hd p c c = 0
  def Rb (p : Params) (v : Vars p) (a b : Fin p.n) : Prop
  lemma Rb_symm {p : Params} {v : Vars p} : Symmetric (Rb p v)
  lemma rtg_symm {p : Params} {v : Vars p} {a b : Fin p.n}
  lemma walk_of_rtg {p : Params} {v : Vars p} {a b : Fin p.n}
  lemma ivt {p : Params} {v : Vars p} {a w : Fin p.n} (ha : v.x a = 1)
  lemma card_ge {p : Params} {v : Vars p} {a w : Fin p.n} (ha : v.x a = 1)
  lemma x_nn {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma x_le_one {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n)
  lemma root_bought {p : Params} {v : Vars p} (h : Feasible p v) : v.x (root p) = 1
  lemma flow_out {p : Params} {v : Vars p} (h : Feasible p v) (a : Arc p)
  lemma connected {p : Params} {v : Vars p} (h : Feasible p v) (w : Fin p.n)
  lemma conn2 {p : Params} {v : Vars p} (h : Feasible p v) {a b : Fin p.n}
  lemma bought_nbr {p : Params} {v : Vars p} (h : Feasible p v) {a b : Fin p.n}
  lemma leaves {p : Params} {v : Vars p} {S : Fin p.n → Prop} {a z : Fin p.n}
  lemma y_eq {p : Params} {v : Vars p} (h : Feasible p v)
  lemma budget_B {p : Params} {v : Vars p} (h : Feasible p v)
  lemma list_sum_le {p : Params} (l : List (Fin p.n)) (hl : l.Nodup) (S : Finset (Fin p.n))
  def gr (p : Params) : SimpleGraph (Fin p.n) where
  lemma walk_exists {p : Params} {v : Vars p} {a b : Fin p.n} (ha : v.x a = 1)
  lemma cheap_walk {p : Params} (r : Fin p.n) : ∀ {a b : Fin p.n} (q : (gr p).Walk a b)
  lemma x_unr {p : Params} {v : Vars p} (h : Feasible p v) {w : Fin p.n} (hu : Unr p w)
  lemma cut1 {p : Params} {v : Vars p} (h : Feasible p v)
  lemma cut2 {p : Params} {v : Vars p} (h : Feasible p v)
  lemma cut5 {p : Params} {v : Vars p} (h : Feasible p v)
  lemma cut8 {p : Params} {v : Vars p} (h : Feasible p v)
  lemma farList_ne_root {p : Params} {w : Fin p.n} (hw : w ∈ farList p) : w ≠ root p
  lemma key9 {p : Params} {v : Vars p} (h : Feasible p v) {w : Fin p.n}
  lemma cut9 {p : Params} {v : Vars p} (h : Feasible p v)
  lemma greedy_le (b : ℝ) : ∀ (L : List ℝ), (∀ x ∈ L, 0 ≤ x) → L.Pairwise (· ≤ ·) →
  lemma cut6 {p : Params} {v : Vars p} (h : Feasible p v)
  lemma coverPre_sublist {n : ℕ} (rem : ℝ) (c : Fin n → ℝ)
  lemma sum_eraseIdx {n : ℕ} (c : Fin n → ℝ)
  lemma erase_step {n : ℕ} (c : Fin n → ℝ) (C : List (Fin n)) (mn rem : ℝ)
  lemma reduceAux_inv {n : ℕ} (rem : ℝ) (c : Fin n → ℝ) (C0 : List (Fin n))
  lemma sortedCand_mem {p : Params} {w : Fin p.n} (hw : w ∈ sortedCand p)
  lemma sortedCand_nodup (p : Params) : (sortedCand p).Nodup
  lemma list_x_all {p : Params} {v : Vars p} (l : List (Fin p.n))
  lemma list_x_sum {p : Params} {v : Vars p} (h : Feasible p v) (l : List (Fin p.n))
  lemma cut7 {p : Params} {v : Vars p} (h : Feasible p v)
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Corridor
import Mathlib.Combinatorics.SimpleGraph.Paths

open BigOperators Finset

namespace EvoCut.Corridor.CutProof

open Classical

/-- Two cells are joined by an edge (either order). -/
def adjR (p : Params) (a b : Fin p.n) : Prop :=
  ∃ e, (p.eu e = a ∧ p.ev e = b) ∨ (p.ev e = a ∧ p.eu e = b)

/-- The neighbours of a cell as a finset. -/
noncomputable def adjFin (p : Params) (a : Fin p.n) : Finset (Fin p.n) :=
  Finset.univ.filter (fun b => adjR p a b)

/-- There is a walk of exactly k edges from a to b. -/
def walkLen (p : Params) : ℕ → Fin p.n → Fin p.n → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ∃ c, adjR p a c ∧ walkLen p k c b

/-- BFS hop distance from c to w (10^9 if unreachable, as the Python default). -/
noncomputable def hd (p : Params) (c w : Fin p.n) : ℕ :=
  if ∃ k, walkLen p k c w then sInf {k | walkLen p k c w} else 10 ^ 9

/-- Walks from r whose cost (nodes after r, including the last) is c. -/
inductive Cheap (p : Params) (r : Fin p.n) : Fin p.n → ℝ → Prop
  | base : Cheap p r r 0
  | step {u w : Fin p.n} {c : ℝ} : Cheap p r u c → adjR p u w → Cheap p r w (c + p.cost w)

/-- Python's `nonneg` flag. -/
def NonNeg (p : Params) : Prop := ∀ i, -(1e-9 : ℝ) ≤ p.cost i

/-- The cells fixed to 0 (`unreach`): too expensive to connect to some reserve. -/
def Unr (p : Params) (w : Fin p.n) : Prop :=
  NonNeg p ∧ (∀ r, p.reserve r ≠ w) ∧
    ∃ r, ¬ ∃ c, Cheap p (p.reserve r) w c ∧ c ≤ p.budget + 1e-9

/-- Lmax of the global hop lower bound. -/
noncomputable def Lmax (p : Params) : ℕ :=
  max 1 ((Finset.univ.image (fun r : Fin p.nR => hd p (root p) (p.reserve r) + 1)).sup id)

/-- The ring-skip test for a reserve c. -/
def ringSkip (p : Params) (c : Fin p.n) : Prop :=
  if c = root p then ∀ r : Fin p.nR, hd p c (p.reserve r) ≤ 1 else hd p c (root p) ≤ 1

/-- Greedy count of the cheapest costs fitting in the budget. -/
noncomputable def cntGreedy (b : ℝ) : ℝ → List ℝ → ℕ
  | _, [] => 0
  | t, c :: l => if t + c ≤ b + 1e-9 then 1 + cntGreedy b (t + c) l else 0

/-- Ucnt: the cheapest-count bound on the reachable cells. -/
noncomputable def Ucnt (p : Params) : ℕ :=
  cntGreedy p.budget 0
    ((((List.finRange p.n).filter (fun w => decide (¬ Unr p w))).map p.cost).mergeSort
      (fun a b => decide (a ≤ b)))

/-- Remaining budget after the mandatory reserve costs. -/
noncomputable def remB (p : Params) : ℝ :=
  p.budget - ∑ t ∈ Finset.univ.image p.reserve, p.cost t

/-- Candidates sorted by density (utility/cost, then utility) descending, stable. -/
noncomputable def sortedCand (p : Params) : List (Fin p.n) :=
  ((List.finRange p.n).filter (fun w =>
      decide ((∀ r, p.reserve r ≠ w) ∧ ¬ Unr p w ∧ p.cost w > 1e-9))).mergeSort
    (fun a b => decide (p.utility b / p.cost b < p.utility a / p.cost a ∨
      (p.utility b / p.cost b = p.utility a / p.cost a ∧ p.utility b ≤ p.utility a)))

/-- Prefix of the list until the cumulative cost exceeds rem (inclusive). -/
noncomputable def coverPre {n : ℕ} (rem : ℝ) (c : Fin n → ℝ) : List (Fin n) → ℝ → List (Fin n)
  | [], _ => []
  | v :: l, t => if t + c v > rem + 1e-9 then [v] else v :: coverPre rem c l (t + c v)

/-- The removal loop that drops a cheapest element while the cover remains a cover. -/
noncomputable def reduceAux {n : ℕ} (rem : ℝ) (c : Fin n → ℝ) : ℕ → List (Fin n) → List (Fin n)
  | 0, C => C
  | k + 1, C =>
    match C with
    | [] => []
    | v0 :: rest =>
      if rest.length = 0 then C else
        if ((C.map c).sum - C.foldr (fun v a => min (c v) a) (c v0)) > rem + 1e-9 then
          reduceAux rem c k
            (C.eraseIdx (C.findIdx (fun v =>
              decide (|c v - C.foldr (fun v a => min (c v) a) (c v0)| < 1e-12))))
        else C

/-- The initial cover C before the removal loop. -/
noncomputable def cover0 (p : Params) : List (Fin p.n) :=
  coverPre (remB p) p.cost (sortedCand p) 0

/-- The final cover C after the removal loop. -/
noncomputable def cover1 (p : Params) : List (Fin p.n) :=
  reduceAux (remB p) p.cost (cover0 p).length (cover0 p)

/-- The far nodes sorted by utility descending (stable). -/
noncomputable def farList (p : Params) : List (Fin p.n) :=
  ((List.finRange p.n).filter (fun w =>
      decide ((∀ r, p.reserve r ≠ w) ∧ ¬ Unr p w ∧ (∃ k, walkLen p k (root p) w) ∧
        2 ≤ hd p (root p) w))).mergeSort
    (fun a b => decide (p.utility b ≤ p.utility a))

/-- The cut: every constraint added by the Python code. -/
noncomputable def Cut (p : Params) (v : Vars p) : Prop :=
  -- reserve neighbours
  ((∃ r1 r2 : Fin p.nR, p.reserve r1 ≠ p.reserve r2) →
    ∀ t : Fin p.n, (∃ r, p.reserve r = t) → (adjFin p t).Nonempty →
      1 ≤ ∑ u ∈ adjFin p t, (v.x u : ℝ)) ∧
  -- global hop lower bound
  ((∀ r : Fin p.nR, ∃ k, walkLen p k (root p) (p.reserve r)) → 1 < Lmax p →
    (Lmax p : ℝ) ≤ v.y) ∧
  -- unreachable cells are not bought
  (∀ w : Fin p.n, Unr p w → v.x w = 0) ∧
  -- flow-out
  (∀ a : Arc p, ¬ Unr p (tail p a) → v.f a ≤ (p.n : ℝ) * (v.x (tail p a) : ℝ)) ∧
  -- inner rings k=1
  (∀ r : Fin p.nR, ¬ ringSkip p (p.reserve r) →
    (Finset.univ.filter (fun w => hd p (p.reserve r) w = 2 ∧ ¬ Unr p w)).Nonempty →
    1 ≤ ∑ w ∈ Finset.univ.filter (fun w => hd p (p.reserve r) w = 2 ∧ ¬ Unr p w),
      (v.x w : ℝ)) ∧
  -- cheapest-count cardinality
  (NonNeg p → Ucnt p < (Finset.univ.filter (fun w => ¬ Unr p w)).card →
    v.y ≤ (Ucnt p : ℝ)) ∧
  -- density cover
  (NonNeg p → -(1e-9 : ℝ) ≤ remB p → remB p + 1e-9 < ((cover0 p).map p.cost).sum →
    2 ≤ (cover0 p).length → 2 ≤ (cover1 p).length → (cover1 p).length ≤ 40 →
    (((cover1 p).map (fun w => (v.x w : ℝ))).sum ≤ ((cover1 p).length : ℝ) - 1)) ∧
  -- hop rows for the top far nodes
  (∀ w ∈ (farList p).take 6,
    (((hd p (root p) w + 1 : ℕ) : ℝ) * (v.x w : ℝ) ≤ v.y)) ∧
  -- two-layer rows
  (∀ w ∈ ((farList p).take 6).take 5,
    ((adjFin p w) = ∅ → v.x w = 0) ∧
    ((adjFin p w).Nonempty → root p ∉ insert w (adjFin p w) →
      ((Finset.univ.filter (fun u => u ∉ insert w (adjFin p w) ∧
          ∃ b ∈ insert w (adjFin p w), adjR p b u)) = ∅ → v.x w = 0) ∧
      ((Finset.univ.filter (fun u => u ∉ insert w (adjFin p w) ∧
          ∃ b ∈ insert w (adjFin p w), adjR p b u)).Nonempty →
        2 * (v.x w : ℝ) ≤ (∑ u ∈ adjFin p w, (v.x u : ℝ)) +
          ∑ u ∈ Finset.univ.filter (fun u => u ∉ insert w (adjFin p w) ∧
            ∃ b ∈ insert w (adjFin p w), adjR p b u), (v.x u : ℝ))))

private lemma adjR_symm' {p : Params} {a b : Fin p.n} (h : adjR p a b) : adjR p b a := by
  obtain ⟨e, he⟩ := h
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨e, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨e, Or.inl ⟨h2, h1⟩⟩

private lemma arc_adj (p : Params) (a : Arc p) : adjR p (tail p a) (head p a) := by
  unfold tail head
  split_ifs
  · exact ⟨a.1, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨a.1, Or.inl ⟨rfl, rfl⟩⟩

private lemma walkLen_snoc {p : Params} : ∀ (k : ℕ) {a b c : Fin p.n},
    walkLen p k a b → adjR p b c → walkLen p (k + 1) a c
  | 0, a, b, c, h, hbc => by
      have h' : a = b := h
      subst h'
      exact ⟨c, hbc, rfl⟩
  | k + 1, a, b, c, ⟨d, had, hdb⟩, hbc => ⟨d, had, walkLen_snoc k hdb hbc⟩

private lemma hd_spec {p : Params} {c w : Fin p.n} (h : ∃ k, walkLen p k c w) :
    walkLen p (hd p c w) c w ∧ ∀ k, walkLen p k c w → hd p c w ≤ k := by
  have hd_eq : hd p c w = sInf {k | walkLen p k c w} := by unfold hd; rw [if_pos h]
  rw [hd_eq]
  exact ⟨Nat.sInf_mem h, fun k hk => Nat.sInf_le hk⟩

private lemma hd_succ {p : Params} {c w w' : Fin p.n} (h : ∃ k, walkLen p k c w)
    (hadj : adjR p w w') : hd p c w' ≤ hd p c w + 1 := by
  have hs := hd_spec h
  have h2 : ∃ k, walkLen p k c w' := ⟨_, walkLen_snoc _ hs.1 hadj⟩
  exact (hd_spec h2).2 _ (walkLen_snoc _ hs.1 hadj)

private lemma hd_self {p : Params} (c : Fin p.n) : hd p c c = 0 := by
  have := (hd_spec (p := p) (c := c) (w := c) ⟨0, rfl⟩).2 0 rfl
  omega

/-- Adjacent cells that are both bought. -/
private def Rb (p : Params) (v : Vars p) (a b : Fin p.n) : Prop :=
  v.x a = 1 ∧ v.x b = 1 ∧ adjR p a b

private lemma Rb_symm {p : Params} {v : Vars p} : Symmetric (Rb p v) :=
  fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, adjR_symm' h3⟩

private lemma rtg_symm {p : Params} {v : Vars p} {a b : Fin p.n}
    (h : Relation.ReflTransGen (Rb p v) a b) : Relation.ReflTransGen (Rb p v) b a :=
  Relation.ReflTransGen.symmetric Rb_symm h

private lemma walk_of_rtg {p : Params} {v : Vars p} {a b : Fin p.n}
    (h : Relation.ReflTransGen (Rb p v) a b) : ∃ k, walkLen p k a b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, walkLen_snoc k hk hbc.2.2⟩

private lemma ivt {p : Params} {v : Vars p} {a w : Fin p.n} (ha : v.x a = 1)
    (h : Relation.ReflTransGen (Rb p v) a w) :
    ∀ j ≤ hd p a w, ∃ u, v.x u = 1 ∧ hd p a u = j := by
  induction h with
  | refl => intro j hj; rw [hd_self] at hj; exact ⟨a, ha, by rw [hd_self]; omega⟩
  | @tail b c hab hbc ih =>
    intro j hj
    by_cases hjb : j ≤ hd p a b
    · exact ih j hjb
    · have := hd_succ (walk_of_rtg hab) hbc.2.2
      exact ⟨c, hbc.2.1, by omega⟩

private lemma card_ge {p : Params} {v : Vars p} {a w : Fin p.n} (ha : v.x a = 1)
    (h : Relation.ReflTransGen (Rb p v) a w) :
    hd p a w + 1 ≤ (Finset.univ.filter (fun i => v.x i = 1)).card := by
  have hsub : Finset.range (hd p a w + 1) ⊆
      (Finset.univ.filter (fun i => v.x i = 1)).image (hd p a) := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨u, hu, hu2⟩ := ivt ha h j (by omega)
    exact Finset.mem_image.2 ⟨u, by simp [hu], hu2⟩
  calc hd p a w + 1 = (Finset.range (hd p a w + 1)).card := by simp
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le

private lemma x_nn {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n) :
    (0 : ℝ) ≤ (v.x i : ℝ) := by
  rcases h.hx_bin i with h0 | h0 <;> simp [h0]

private lemma x_le_one {p : Params} {v : Vars p} (h : Feasible p v) (i : Fin p.n) :
    (v.x i : ℝ) ≤ 1 := by
  rcases h.hx_bin i with h0 | h0 <;> simp [h0]

private lemma root_bought {p : Params} {v : Vars p} (h : Feasible p v) : v.x (root p) = 1 :=
  h.hreserve ⟨0, p.hnR⟩

private lemma flow_out {p : Params} {v : Vars p} (h : Feasible p v) (a : Arc p) :
    v.f a ≤ (p.n : ℝ) * (v.x (tail p a) : ℝ) := by
  rcases h.hx_bin (tail p a) with h0 | h1
  · rw [h0]
    simp only [Int.cast_zero, mul_zero]
    have hbal := h.hbalance (tail p a)
    have hne : tail p a ≠ root p := by
      intro he; have := root_bought h; rw [← he, h0] at this; exact absurd this (by norm_num)
    rw [if_neg hne, h0] at hbal
    have hin : ∑ a' ∈ Finset.univ.filter (fun a' : Arc p => head p a' = tail p a), v.f a' = 0 := by
      apply Finset.sum_eq_zero
      intro a' ha'
      rw [Finset.mem_filter] at ha'
      have h1 := h.harc a'
      rw [ha'.2, h0] at h1
      simp only [Int.cast_zero, mul_zero] at h1
      exact le_antisymm h1 (h.hf_nn a')
    rw [hin] at hbal
    simp only [Int.cast_zero, zero_add, add_zero] at hbal
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => h.hf_nn a')).1 hbal.symm a
      (by simp)
    exact le_of_eq hz
  · rw [h1]
    have := h.harc a
    have h2 := x_le_one h (head p a)
    have hn : (0 : ℝ) ≤ p.n := Nat.cast_nonneg _
    simp only [Int.cast_one, mul_one]
    nlinarith [x_nn h (head p a)]

private lemma connected {p : Params} {v : Vars p} (h : Feasible p v) (w : Fin p.n)
    (hw : v.x w = 1) : Relation.ReflTransGen (Rb p v) (root p) w := by
  by_contra hcon
  set T : Finset (Fin p.n) := Finset.univ.filter
    (fun w => v.x w = 1 ∧ ¬ Relation.ReflTransGen (Rb p v) (root p) w) with hT
  have hw0T : w ∈ T := by simp [hT, hw, hcon]
  have hroot : root p ∉ T := by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
    intro _; exact Relation.ReflTransGen.refl
  have hsum : ∀ (g : Arc p → Fin p.n) (f : Arc p → ℝ),
      ∑ j ∈ T, ∑ a ∈ Finset.univ.filter (fun a => g a = j), f a =
        ∑ a ∈ Finset.univ.filter (fun a => g a ∈ T), f a := by
    intro g f
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases ha : g a ∈ T
    · rw [Finset.sum_eq_single (g a)]
      · simp [ha]
      · intro b _ hb; simp [Ne.symm hb]
      · intro hn; exact absurd ha hn
    · simp only [ha, if_false]
      apply Finset.sum_eq_zero
      intro b hb
      have : g a ≠ b := fun he => ha (he ▸ hb)
      simp [this]
  have hbal : ∑ j ∈ T, ((∑ a ∈ Finset.univ.filter (fun a : Arc p => head p a = j), v.f a) +
      (if j = root p then v.y else 0)) = ∑ j ∈ T, ((v.x j : ℝ) +
      ∑ a ∈ Finset.univ.filter (fun a : Arc p => tail p a = j), v.f a) :=
    Finset.sum_congr rfl (fun j _ => h.hbalance j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hbal
  have hroot0 : ∑ j ∈ T, (if j = root p then v.y else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    rintro rfl
    exact hroot hj
  rw [hroot0, hsum, hsum] at hbal
  have hle : ∑ a ∈ Finset.univ.filter (fun a : Arc p => head p a ∈ T), v.f a ≤
      ∑ a ∈ Finset.univ.filter (fun a : Arc p => tail p a ∈ T), v.f a := by
    calc _ = ∑ a ∈ Finset.univ.filter (fun a : Arc p => head p a ∈ T ∧ tail p a ∈ T), v.f a := by
          symm
          apply Finset.sum_subset
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.1
          · intro a ha hn
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at ha hn
            have hht : head p a ∈ T := ha
            have htt : tail p a ∉ T := hn hht
            have hxt : v.x (tail p a) = 0 := by
              rcases h.hx_bin (tail p a) with h0 | h1
              · exact h0
              · exfalso
                have hr : Relation.ReflTransGen (Rb p v) (root p) (tail p a) := by
                  by_contra hnr
                  exact htt (by simp [hT, h1, hnr])
                have hhx : v.x (head p a) = 1 := by
                  simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hht
                  exact hht.1
                have : Relation.ReflTransGen (Rb p v) (root p) (head p a) :=
                  hr.tail ⟨h1, hhx, arc_adj p a⟩
                simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hht
                exact hht.2 this
            have := flow_out h a
            rw [hxt] at this
            simp only [Int.cast_zero, mul_zero] at this
            exact le_antisymm this (h.hf_nn a)
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2
          · intro a _ _; exact h.hf_nn a
  have hxT : ∑ j ∈ T, (v.x j : ℝ) = T.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj.1]
  have hpos : (0 : ℝ) < T.card := by
    exact_mod_cast Finset.card_pos.2 ⟨w, hw0T⟩
  linarith

private lemma conn2 {p : Params} {v : Vars p} (h : Feasible p v) {a b : Fin p.n}
    (ha : v.x a = 1) (hb : v.x b = 1) : Relation.ReflTransGen (Rb p v) a b :=
  (rtg_symm (connected h a ha)).trans (connected h b hb)

private lemma bought_nbr {p : Params} {v : Vars p} (h : Feasible p v) {a b : Fin p.n}
    (ha : v.x a = 1) (hb : v.x b = 1) (hab : a ≠ b) : ∃ c, v.x c = 1 ∧ adjR p a c := by
  rcases (conn2 h ha hb).cases_head with he | ⟨c, hc, _⟩
  · exact absurd he hab
  · exact ⟨c, hc.2.1, hc.2.2⟩

private lemma leaves {p : Params} {v : Vars p} {S : Fin p.n → Prop} {a z : Fin p.n}
    (haS : S a) (hz : ¬ S z) (h : Relation.ReflTransGen (Rb p v) a z) :
    ∃ b u, S b ∧ ¬ S u ∧ Rb p v b u := by
  revert hz
  induction h with
  | refl => intro hz; exact absurd haS hz
  | @tail b c hab hbc ih =>
    intro hz
    by_cases hb : S b
    · exact ⟨b, c, hb, hz, hbc⟩
    · exact ih hb

private lemma y_eq {p : Params} {v : Vars p} (h : Feasible p v) :
    v.y = ((Finset.univ.filter (fun i => v.x i = 1)).card : ℝ) := by
  rw [h.hsource, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  rcases h.hx_bin i with h0 | h0 <;> simp [h0]

private lemma budget_B {p : Params} {v : Vars p} (h : Feasible p v) :
    ∑ i ∈ Finset.univ.filter (fun i => v.x i = 1), p.cost i ≤ p.budget := by
  have := h.hbudget
  rw [Finset.sum_filter]
  calc _ = ∑ i, p.cost i * (v.x i : ℝ) :=
        Finset.sum_congr rfl (fun i _ => by rcases h.hx_bin i with h0 | h0 <;> simp [h0])
    _ ≤ _ := this

private lemma list_sum_le {p : Params} (l : List (Fin p.n)) (hl : l.Nodup) (S : Finset (Fin p.n))
    (hS : ∀ u ∈ l, u ∈ S) : (l.map p.cost).sum ≤ ∑ i ∈ S, p.cost i := by
  rw [← List.sum_toFinset p.cost hl]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => hS u (List.mem_toFinset.1 hu))
    (fun i _ _ => p.hcost_nn i)

private def gr (p : Params) : SimpleGraph (Fin p.n) where
  Adj := adjR p
  symm := fun _ _ h => adjR_symm' h
  loopless := ⟨fun a ⟨e, he⟩ => by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact p.hloop e (h1.trans h2.symm)
    · exact p.hloop e (h2.trans h1.symm)⟩

private lemma walk_exists {p : Params} {v : Vars p} {a b : Fin p.n} (ha : v.x a = 1)
    (h : Relation.ReflTransGen (Rb p v) a b) :
    ∃ q : (gr p).Walk a b, ∀ u ∈ q.support, v.x u = 1 := by
  induction h with
  | refl => exact ⟨SimpleGraph.Walk.nil, by simpa using ha⟩
  | @tail b c hab hbc ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q.concat (show (gr p).Adj b c from hbc.2.2), ?_⟩
    intro u hu
    rw [SimpleGraph.Walk.support_concat, List.concat_eq_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hq u hu
    · simp only [List.mem_singleton] at hu
      rw [hu]; exact hbc.2.1

private lemma cheap_walk {p : Params} (r : Fin p.n) : ∀ {a b : Fin p.n} (q : (gr p).Walk a b)
    (c : ℝ), Cheap p r a c → Cheap p r b (c + (q.support.tail.map p.cost).sum) := by
  intro a b q
  induction q with
  | nil => intro c hc; simpa using hc
  | @cons a a' b hadj q ih =>
    intro c hc
    have h1 := ih (c + p.cost a') (Cheap.step hc hadj)
    have e : c + (((SimpleGraph.Walk.cons hadj q).support.tail).map p.cost).sum =
        c + p.cost a' + (q.support.tail.map p.cost).sum := by
      rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_eq_cons q]
      simp [add_assoc]
    rw [e]; exact h1

private lemma x_unr {p : Params} {v : Vars p} (h : Feasible p v) {w : Fin p.n} (hu : Unr p w) :
    v.x w = 0 := by
  by_contra hne
  have hw : v.x w = 1 := (h.hx_bin w).resolve_left hne
  obtain ⟨_, _, r, hr⟩ := hu
  have hr1 : v.x (p.reserve r) = 1 := h.hreserve r
  obtain ⟨q, hq⟩ := walk_exists hr1 (conn2 h hr1 hw)
  have hc := cheap_walk (p.reserve r) q.bypass 0 Cheap.base
  apply hr
  refine ⟨_, hc, ?_⟩
  have hnd : (q.bypass.support.tail).Nodup :=
    (SimpleGraph.Walk.IsPath.support_nodup q.bypass_isPath).sublist (List.tail_sublist _)
  have := list_sum_le (p := p) q.bypass.support.tail hnd
    (Finset.univ.filter (fun i => v.x i = 1)) (by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hq u (SimpleGraph.Walk.support_bypass_subset q
        (List.mem_of_mem_tail hu)))
  have := budget_B h
  linarith

private lemma cut1 {p : Params} {v : Vars p} (h : Feasible p v) :
    (∃ r1 r2 : Fin p.nR, p.reserve r1 ≠ p.reserve r2) →
    ∀ t : Fin p.n, (∃ r, p.reserve r = t) → (adjFin p t).Nonempty →
      1 ≤ ∑ u ∈ adjFin p t, (v.x u : ℝ) := by
  rintro ⟨r1, r2, hne⟩ t ⟨r, hr⟩ _
  have hex : ∃ s : Fin p.nR, p.reserve s ≠ t := by
    by_cases h1 : p.reserve r1 = t
    · exact ⟨r2, fun h2 => hne (h1.trans h2.symm)⟩
    · exact ⟨r1, h1⟩
  obtain ⟨s, hs⟩ := hex
  have ht : v.x t = 1 := by rw [← hr]; exact h.hreserve r
  obtain ⟨c, hc, hadj⟩ := bought_nbr h ht (h.hreserve s) (Ne.symm hs)
  have hmem : c ∈ adjFin p t := by simp [adjFin, hadj]
  have := Finset.single_le_sum (f := fun u => (v.x u : ℝ)) (fun i _ => x_nn h i) hmem
  simpa [hc] using this

private lemma cut2 {p : Params} {v : Vars p} (h : Feasible p v) :
    (∀ r : Fin p.nR, ∃ k, walkLen p k (root p) (p.reserve r)) → 1 < Lmax p →
    (Lmax p : ℝ) ≤ v.y := by
  intro _ _
  rw [y_eq h]
  have : Lmax p ≤ (Finset.univ.filter (fun i => v.x i = 1)).card := by
    unfold Lmax
    apply max_le
    · exact Finset.card_pos.2 ⟨root p, by simp [root_bought h]⟩
    · apply Finset.sup_le
      intro b hb
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hb
      exact card_ge (root_bought h) (connected h _ (h.hreserve r))
  exact_mod_cast this

private lemma cut5 {p : Params} {v : Vars p} (h : Feasible p v) :
    ∀ r : Fin p.nR, ¬ ringSkip p (p.reserve r) →
    (Finset.univ.filter (fun w => hd p (p.reserve r) w = 2 ∧ ¬ Unr p w)).Nonempty →
    1 ≤ ∑ w ∈ Finset.univ.filter (fun w => hd p (p.reserve r) w = 2 ∧ ¬ Unr p w),
      (v.x w : ℝ) := by
  intro r hskip _
  have hc := h.hreserve r
  have hex : ∃ t, v.x t = 1 ∧ 2 ≤ hd p (p.reserve r) t := by
    unfold ringSkip at hskip
    by_cases hcr : p.reserve r = root p
    · rw [if_pos hcr] at hskip
      push_neg at hskip
      obtain ⟨r', hr'⟩ := hskip
      exact ⟨p.reserve r', h.hreserve r', by omega⟩
    · rw [if_neg hcr] at hskip
      exact ⟨root p, root_bought h, by omega⟩
  obtain ⟨t, ht, ht2⟩ := hex
  obtain ⟨u, hu, hu2⟩ := ivt hc (conn2 h hc ht) 2 ht2
  have hmem : u ∈ Finset.univ.filter (fun w => hd p (p.reserve r) w = 2 ∧ ¬ Unr p w) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hu2, fun hun => ?_⟩
    have := x_unr h hun
    rw [hu] at this
    exact absurd this (by norm_num)
  have := Finset.single_le_sum (f := fun w => (v.x w : ℝ)) (fun i _ => x_nn h i) hmem
  simpa [hu] using this

private lemma cut8 {p : Params} {v : Vars p} (h : Feasible p v) :
    ∀ w ∈ (farList p).take 6, (((hd p (root p) w + 1 : ℕ) : ℝ) * (v.x w : ℝ) ≤ v.y) := by
  intro w _
  rcases h.hx_bin w with h0 | h1
  · rw [h0]; simpa using h.hy_nn
  · rw [h1, y_eq h]
    have := card_ge (root_bought h) (connected h w h1)
    simp only [Int.cast_one, mul_one]
    exact_mod_cast this

private lemma farList_ne_root {p : Params} {w : Fin p.n} (hw : w ∈ farList p) : w ≠ root p := by
  have := List.mem_mergeSort.1 hw
  simp only [List.mem_filter, decide_eq_true_eq] at this
  intro he
  exact this.2.1 ⟨0, p.hnR⟩ (he ▸ rfl)

private noncomputable def Dset (p : Params) (w : Fin p.n) : Finset (Fin p.n) :=
  Finset.univ.filter (fun u => u ∉ insert w (adjFin p w) ∧
    ∃ b ∈ insert w (adjFin p w), adjR p b u)

private lemma key9 {p : Params} {v : Vars p} (h : Feasible p v) {w : Fin p.n}
    (hw1 : v.x w = 1) (hroot : root p ∉ insert w (adjFin p w)) :
    ∃ u, v.x u = 1 ∧ u ∈ Dset p w := by
  obtain ⟨b, u, hb, hu, hR⟩ := leaves (v := v) (S := fun u => u ∈ insert w (adjFin p w))
    (Finset.mem_insert_self _ _) hroot (conn2 h hw1 (root_bought h))
  refine ⟨u, hR.2.1, ?_⟩
  simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hu, b, hb, hR.2.2⟩

private lemma cut9 {p : Params} {v : Vars p} (h : Feasible p v) :
    ∀ w ∈ ((farList p).take 6).take 5,
    ((adjFin p w) = ∅ → v.x w = 0) ∧
    ((adjFin p w).Nonempty → root p ∉ insert w (adjFin p w) →
      (Dset p w = ∅ → v.x w = 0) ∧
      ((Dset p w).Nonempty →
        2 * (v.x w : ℝ) ≤ (∑ u ∈ adjFin p w, (v.x u : ℝ)) + ∑ u ∈ Dset p w, (v.x u : ℝ))) := by
  intro w hw
  have hwr : w ≠ root p :=
    farList_ne_root (List.mem_of_mem_take (List.mem_of_mem_take hw))
  refine ⟨fun hN => ?_, fun _ hroot => ?_⟩
  · by_contra hx
    have hx1 : v.x w = 1 := (h.hx_bin w).resolve_left hx
    obtain ⟨c, _, hadj⟩ := bought_nbr h hx1 (root_bought h) hwr
    have : c ∈ adjFin p w := by simp [adjFin, hadj]
    rw [hN] at this
    simp at this
  · refine ⟨fun hD => ?_, fun _ => ?_⟩
    · by_contra hx
      have hx1 : v.x w = 1 := (h.hx_bin w).resolve_left hx
      obtain ⟨u, _, hu⟩ := key9 h hx1 hroot
      rw [hD] at hu
      simp at hu
    · rcases h.hx_bin w with h0 | h1
      · rw [h0]
        have s1 : 0 ≤ ∑ u ∈ adjFin p w, (v.x u : ℝ) :=
          Finset.sum_nonneg (fun i _ => x_nn h i)
        have s2 : 0 ≤ ∑ u ∈ Dset p w, (v.x u : ℝ) :=
          Finset.sum_nonneg (fun i _ => x_nn h i)
        simp only [Int.cast_zero, mul_zero]
        linarith
      · obtain ⟨c, hc, hadj⟩ := bought_nbr h h1 (root_bought h) hwr
        obtain ⟨u, hu, huD⟩ := key9 h h1 hroot
        have hcm : c ∈ adjFin p w := by simp [adjFin, hadj]
        have s1 := Finset.single_le_sum (f := fun u => (v.x u : ℝ)) (fun i _ => x_nn h i) hcm
        have s2 := Finset.single_le_sum (f := fun u => (v.x u : ℝ)) (fun i _ => x_nn h i) huD
        simp only [hc, hu, Int.cast_one] at s1 s2
        rw [h1]
        simp only [Int.cast_one]
        linarith

private lemma greedy_le (b : ℝ) : ∀ (L : List ℝ), (∀ x ∈ L, 0 ≤ x) → L.Pairwise (· ≤ ·) →
    ∀ (t : ℝ) (M : Multiset ℝ),
    (∀ m ∈ M, 0 ≤ m) → M ≤ (L : Multiset ℝ) → t + M.sum ≤ b + 1e-9 →
    Multiset.card M ≤ cntGreedy b t L := by
  intro L
  induction L with
  | nil =>
    intro _ _ t M _ hM _
    have : M = 0 := by simpa using hM
    simp [this, cntGreedy]
  | cons c L ih =>
    intro hL0 hsorted t M hnn hM hsum
    have hc0 : 0 ≤ c := hL0 c (List.mem_cons_self ..)
    rw [List.pairwise_cons] at hsorted
    by_cases hM0 : M = 0
    · simp [hM0]
    obtain ⟨M', hcard, hcM, hle, hsum', hnn'⟩ : ∃ M' : Multiset ℝ, Multiset.card M' = Multiset.card M ∧
        c ∈ M' ∧ M' ≤ ((c :: L : List ℝ) : Multiset ℝ) ∧ M'.sum ≤ M.sum ∧ ∀ m ∈ M', 0 ≤ m := by
      by_cases hc : c ∈ M
      · exact ⟨M, rfl, hc, hM, le_rfl, hnn⟩
      · obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hM0
        have hML : M ≤ (L : Multiset ℝ) := by
          have : M ≤ c ::ₘ (L : Multiset ℝ) := hM
          exact (Multiset.le_cons_of_notMem hc).1 this
        have hmL : m ∈ L := by
          have := Multiset.mem_of_le hML hm
          exact_mod_cast this
        have hcm : c ≤ m := hsorted.1 m hmL
        have hm0 := hnn m hm
        refine ⟨c ::ₘ M.erase m, ?_, Multiset.mem_cons_self _ _, ?_, ?_, ?_⟩
        · rw [Multiset.card_cons, Multiset.card_erase_of_mem hm, Nat.pred_eq_sub_one]
          have := Multiset.card_pos_iff_exists_mem.2 ⟨m, hm⟩
          omega
        · exact Multiset.cons_le_cons c ((Multiset.erase_le m M).trans hML)
        · rw [Multiset.sum_cons]
          have := Multiset.sum_erase hm
          linarith
        · intro x hx
          rw [Multiset.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hc0
          · exact hnn x (Multiset.mem_of_mem_erase hx)
    have hE : M'.erase c ≤ (L : Multiset ℝ) := by
      rw [Multiset.erase_le_iff_le_cons]; exact hle
    have hEs : M'.sum = c + (M'.erase c).sum := (Multiset.sum_erase hcM).symm
    have hEnn : 0 ≤ (M'.erase c).sum :=
      Multiset.sum_nonneg (fun x hx => hnn' x (Multiset.mem_of_mem_erase hx))
    have hfit : t + c ≤ b + 1e-9 := by linarith
    have h1 := ih (fun x hx => hL0 x (List.mem_cons_of_mem _ hx)) hsorted.2 (t + c) (M'.erase c)
      (fun x hx => hnn' x (Multiset.mem_of_mem_erase hx)) hE (by linarith)
    have hc2 : Multiset.card (M'.erase c) = Multiset.card M' - 1 := by
      rw [Multiset.card_erase_of_mem hcM, Nat.pred_eq_sub_one]
    have hpos := Multiset.card_pos_iff_exists_mem.2 ⟨c, hcM⟩
    show Multiset.card M ≤ if t + c ≤ b + 1e-9 then 1 + cntGreedy b (t + c) L else 0
    rw [if_pos hfit]
    omega

private lemma cut6 {p : Params} {v : Vars p} (h : Feasible p v) :
    NonNeg p → Ucnt p < (Finset.univ.filter (fun w => ¬ Unr p w)).card → v.y ≤ (Ucnt p : ℝ) := by
  intro _ _
  rw [y_eq h]
  set B := Finset.univ.filter (fun i => v.x i = 1) with hB
  set Lraw : List ℝ := ((List.finRange p.n).filter (fun w => decide (¬ Unr p w))).map p.cost
    with hLraw
  have hs : (Lraw.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b) Lraw
    exact this.imp (by intro a b hab; simpa using hab)
  have hperm : ((Lraw.mergeSort (fun a b => decide (a ≤ b)) : List ℝ) : Multiset ℝ) =
      (Lraw : Multiset ℝ) := Multiset.coe_eq_coe.2 (List.mergeSort_perm _ _)
  have hle : (B.val.map p.cost) ≤ ((Lraw.mergeSort (fun a b => decide (a ≤ b)) : List ℝ) :
      Multiset ℝ) := by
    rw [hperm, hLraw, ← Multiset.map_coe]
    apply Multiset.map_le_map
    rw [Multiset.le_iff_subset B.nodup]
    intro u hu
    have hux : v.x u = 1 := by
      have := Finset.mem_def.1 hu
      simpa [hB] using hu
    rw [Multiset.mem_coe, List.mem_filter]
    refine ⟨List.mem_finRange u, ?_⟩
    simp only [decide_eq_true_eq]
    intro hun
    have := x_unr h hun
    rw [hux] at this
    exact absurd this (by norm_num)
  have hnn : ∀ m ∈ B.val.map p.cost, 0 ≤ m := by
    intro m hm
    obtain ⟨u, _, rfl⟩ := Multiset.mem_map.1 hm
    exact p.hcost_nn u
  have hL0 : ∀ x ∈ Lraw.mergeSort (fun a b => decide (a ≤ b)), 0 ≤ x := by
    intro x hx
    rw [List.mem_mergeSort, hLraw, List.mem_map] at hx
    obtain ⟨u, _, rfl⟩ := hx
    exact p.hcost_nn u
  have := greedy_le p.budget _ hL0 hs 0 (B.val.map p.cost) hnn hle (by
    have h1 := budget_B h
    have h2 : (B.val.map p.cost).sum = ∑ i ∈ B, p.cost i := rfl
    rw [h2]; linarith)
  have hcard : Multiset.card (B.val.map p.cost) = B.card := by simp
  have hU : Ucnt p = cntGreedy p.budget 0 (Lraw.mergeSort (fun a b => decide (a ≤ b))) := rfl
  rw [hU]
  rw [hcard] at this
  exact_mod_cast this

private lemma coverPre_sublist {n : ℕ} (rem : ℝ) (c : Fin n → ℝ) :
    ∀ (l : List (Fin n)) (t : ℝ), List.Sublist (coverPre rem c l t) l := by
  intro l
  induction l with
  | nil => intro t; simp [coverPre]
  | cons v l ih =>
    intro t
    unfold coverPre
    split_ifs
    · exact (List.nil_sublist l).cons₂ v
    · exact (ih _).cons₂ v

private lemma sum_eraseIdx {n : ℕ} (c : Fin n → ℝ) :
    ∀ (C : List (Fin n)) (i : ℕ) (hi : i < C.length),
      ((C.eraseIdx i).map c).sum = (C.map c).sum - c (C[i]) := by
  intro C
  induction C with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ j =>
      have hj : j < l.length := by simpa using hi
      simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      rw [ih j hj]; ring

private lemma erase_step {n : ℕ} (c : Fin n → ℝ) (C : List (Fin n)) (mn rem : ℝ)
    (hs : rem < (C.map c).sum) (hS : (C.map c).sum - mn > rem + 1e-9) :
    rem < ((C.eraseIdx (C.findIdx (fun v => decide (|c v - mn| < 1e-12)))).map c).sum := by
  by_cases hi : C.findIdx (fun v => decide (|c v - mn| < 1e-12)) < C.length
  · rw [sum_eraseIdx c C _ hi]
    have h1 := List.findIdx_getElem (w := hi)
    simp only [decide_eq_true_eq] at h1
    have := abs_lt.1 h1
    linarith
  · rw [List.eraseIdx_of_length_le (by omega)]
    exact hs

private lemma reduceAux_inv {n : ℕ} (rem : ℝ) (c : Fin n → ℝ) (C0 : List (Fin n)) :
    ∀ (k : ℕ) (C : List (Fin n)), List.Sublist C C0 → rem < (C.map c).sum →
      List.Sublist (reduceAux rem c k C) C0 ∧ rem < ((reduceAux rem c k C).map c).sum := by
  intro k
  induction k with
  | zero => intro C hC hs; exact ⟨hC, hs⟩
  | succ k ih =>
    intro C hC hs
    cases C with
    | nil => exact ⟨hC, hs⟩
    | cons v0 rest =>
      simp only [reduceAux]
      split_ifs with h0 hcond
      · exact ⟨hC, hs⟩
      · apply ih
        · exact (List.eraseIdx_sublist _ _).trans hC
        · exact erase_step c _ _ rem hs hcond
      · exact ⟨hC, hs⟩

private lemma sortedCand_mem {p : Params} {w : Fin p.n} (hw : w ∈ sortedCand p) :
    (∀ r, p.reserve r ≠ w) := by
  unfold sortedCand at hw
  have := List.mem_mergeSort.1 hw
  simp only [List.mem_filter, decide_eq_true_eq] at this
  exact this.2.1

private lemma sortedCand_nodup (p : Params) : (sortedCand p).Nodup := by
  unfold sortedCand
  exact (List.mergeSort_perm _ _).nodup_iff.2 ((List.nodup_finRange p.n).filter _)

private lemma list_x_all {p : Params} {v : Vars p} (l : List (Fin p.n))
    (hl : ∀ w ∈ l, v.x w = 1) : (l.map (fun w => (v.x w : ℝ))).sum = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)), hl a (List.mem_cons_self ..)]
    push_cast; ring

private lemma list_x_sum {p : Params} {v : Vars p} (h : Feasible p v) (l : List (Fin p.n)) :
    (l.map (fun w => (v.x w : ℝ))).sum ≤ (l.length : ℝ) - 1 ∨ ∀ w ∈ l, v.x w = 1 := by
  induction l with
  | nil => right; simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rcases ih with ih | ih
    · left
      have := x_le_one h a
      push_cast; linarith
    · rcases h.hx_bin a with h0 | h1
      · left
        rw [list_x_all l ih, h0]
        push_cast; simp
      · right
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact h1
        · exact ih w hw

private lemma cut7 {p : Params} {v : Vars p} (h : Feasible p v) :
    NonNeg p → -(1e-9 : ℝ) ≤ remB p → remB p + 1e-9 < ((cover0 p).map p.cost).sum →
    2 ≤ (cover0 p).length → 2 ≤ (cover1 p).length → (cover1 p).length ≤ 40 →
    (((cover1 p).map (fun w => (v.x w : ℝ))).sum ≤ ((cover1 p).length : ℝ) - 1) := by
  intro _ _ hsum _ _ _
  have hsub0 : List.Sublist (cover0 p) (sortedCand p) := coverPre_sublist _ _ _ _
  obtain ⟨hsub1, hsum1⟩ := reduceAux_inv (remB p) p.cost (cover0 p) (cover0 p).length
    (cover0 p) (List.Sublist.refl _) (by linarith)
  have hsub : List.Sublist (cover1 p) (sortedCand p) := hsub1.trans hsub0
  have hnd : (cover1 p).Nodup := hsub.nodup (sortedCand_nodup p)
  rcases list_x_sum h (cover1 p) with hok | hall
  · exact hok
  · exfalso
    have hnres : ∀ w ∈ cover1 p, ∀ r, p.reserve r ≠ w := fun w hw => sortedCand_mem (hsub.subset hw)
    set Bs := Finset.univ.filter (fun i => v.x i = 1) with hBs
    set R := Finset.univ.image p.reserve with hR
    have hdisj : Disjoint R (cover1 p).toFinset := by
      rw [Finset.disjoint_left]
      intro u hu hu2
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hu
      exact hnres _ (List.mem_toFinset.1 hu2) r rfl
    have hsubB : R ∪ (cover1 p).toFinset ⊆ Bs := by
      intro u hu
      simp only [hBs, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_union.1 hu with hu | hu
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hu
        exact h.hreserve r
      · exact hall u (List.mem_toFinset.1 hu)
    have h1 : ∑ i ∈ R ∪ (cover1 p).toFinset, p.cost i ≤ ∑ i ∈ Bs, p.cost i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubB (fun i _ _ => p.hcost_nn i)
    rw [Finset.sum_union hdisj, List.sum_toFinset p.cost hnd] at h1
    have h2 := budget_B h
    have h3 : remB p = p.budget - ∑ t ∈ R, p.cost t := rfl
    have hsum1' : remB p < ((cover1 p).map p.cost).sum := hsum1
    have h4 : ∑ i ∈ Bs, p.cost i ≤ p.budget := h2
    linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v h
  exact ⟨cut1 h, cut2 h, fun w hw => x_unr h hw, fun a _ => flow_out h a, cut5 h, cut6 h,
    cut7 h, cut8 h, cut9 h⟩
