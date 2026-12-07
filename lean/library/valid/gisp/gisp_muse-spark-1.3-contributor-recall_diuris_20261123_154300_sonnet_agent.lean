/- LIBRARY LABELS
name:       gisp_muse-spark-1.3-contributor-recall_diuris_20261123_154300_sonnet_agent
claim:      valid
problem:    gisp
python:     gisp_muse-spark-1.3-contributor-recall_diuris_20261123_154300_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       The textbook stable-set join (complete-split / clique-cover) inequality says if H is a permanent clique completely joined by permanent edges to R then sum_R x + k sum_H x <= k for k>=alpha(R). Take H={h} a single hub and R twelve common permanent neighbours partitioned into six disjoint permanent edges a1-b1,...,a6-b6, so R is covered by 6 permanent cliques and alpha(R)<=6 whatever the other edges...
families:   star or matching around a hub; edge conflict; odd cycle or wheel
labels:     hub neighborhood matching (clique/star-matching) inequality; edge packing on neighbors of a hub: sum over 6 disjoint neighbor edges plus 6 x_h <= 6; lifted edge (conflict) constraint x_u + x_v <= 1; odd-cycle/triangle-type conflict of permanent edges around a hub; strong linking of hub to matched pairs
techniques: every node in the CPython-set-ordered neighbor list is permanently adjacent to the hub (invariant preserved through set insertion, probing and resizing); membership invariant over a hash table: setting a slot to an allowed key preserves the property that all stored keys satisfy it; every pair produced by the greedy pairing loop is a permanent edge whose endpoints are both adjacent to the hub; induction on the list in the greedy pairing recursion, case split on used/find? results; permanent edge constraint gives x_a + x_b <= 1 for adjacent nodes; sum of a list of terms each bounded by c is at most length times c; case split on binary x_h: if 0, each of the 6 pairs sums to at most 1; if x_h = 1, every neighbor of the hub is 0 so each pair sums to 0, giving 6 x_h <= 6
summary:    The cut states that for any hub with at least 6 greedily found disjoint permanent edges among its neighbors, the sum of x over the first 6 pairs plus 6 x_h is at most 6. The proof shows via invariants on the simulated Python set and greedy pairing that all pairs are permanent edges inside the hub's neighborhood, then splits on x_h: if 0, each pair contributes at most 1; if 1, all neighbors are forced to 0 by the edge constraints.
lines:      239 (proof part 151)
prover:     sonnet agent   source: gisp_muse-spark-1.3-contributor-recall_diuris_20261123_154300_sonnet_agent   added: 2026-12-01
lemmas:
  def permAdj (p : Params) (a b : Fin p.n) : Prop
  def pySetEmpty : PySet := ⟨List.replicate 8 none, 0, 0⟩
  def probeSlot (tab : List (Option ℕ)) (mask k : ℕ) : ℕ → ℕ → ℕ → ℕ × Bool
  def pyResize (s : PySet) (minused : ℕ) : PySet
  def pyInsert (s : PySet) (k : ℕ) : PySet
  def hubNbrs (p : Params) (h : Fin p.n) : List (Fin p.n)
  def hubHasSix (p : Params) (h : Fin p.n) : Prop
  lemma set_inv (Q : ℕ → Prop) (tab : List (Option ℕ)) (i k : ℕ) (hk : Q k)
  lemma resize_inv (Q : ℕ → Prop) (newsize mask : ℕ) (l : List (Option ℕ))
  lemma insert_inv (Q : ℕ → Prop) (s : PySet) (k : ℕ) (hk : Q k)
  lemma nbrs_adj (p : Params) (h a : Fin p.n) (ha : a ∈ hubNbrs p h) : permAdj p h a
  lemma pairs_aux (p : Params) (h : Fin p.n) : ∀ (l used : List (Fin p.n)),
  lemma adj_le (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Fin p.n)
  lemma list_sum_le (p : Params) (v : Vars p) (hf : Feasible p v) (L : List (Fin p.n × Fin p.n))
  theorem cut_valid : formulation.ValidCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Gisp

open BigOperators Finset

namespace EvoCut.Gisp.CutProof

/-- Permanent adjacency of two nodes (either orientation of a permanent edge). -/
def permAdj (p : Params) (a b : Fin p.n) : Prop :=
  ∃ e : Fin p.nP, (p.pu e = a ∧ p.pv e = b) ∨ (p.pu e = b ∧ p.pv e = a)

/-- State of a CPython integer set: hash table, fill count and used count. -/
structure PySet where
  tab : List (Option ℕ)
  fill : ℕ
  used : ℕ

/-- Empty CPython set (table of size 8). -/
def pySetEmpty : PySet := ⟨List.replicate 8 none, 0, 0⟩

/-- CPython probe sequence for key `k` (linear probes then perturbation): slot found and whether key is present. -/
def probeSlot (tab : List (Option ℕ)) (mask k : ℕ) : ℕ → ℕ → ℕ → ℕ × Bool
  | 0, i, _ => (i, false)
  | fuel + 1, i, perturb =>
    match (List.range (if i + 9 ≤ mask then 10 else 1)).find?
        (fun d => match tab.getD (i + d) none with
                  | none => true
                  | some j => j == k) with
    | some d => (i + d, (tab.getD (i + d) none).isSome)
    | none => probeSlot tab mask k fuel ((i * 5 + 1 + perturb / 32) % (mask + 1)) (perturb / 32)

/-- CPython set resize: reinsert the keys in old table order into a table large enough for `minused`. -/
def pyResize (s : PySet) (minused : ℕ) : PySet :=
  let newsize := max 8 (2 ^ (Nat.log 2 minused + 1))
  let mask := newsize - 1
  s.tab.foldl
    (fun acc o =>
      match o with
      | none => acc
      | some k =>
        let r := probeSlot acc.tab mask k (k + newsize + 64) (k % newsize) k
        { acc with tab := acc.tab.set r.1 (some k) })
    ⟨List.replicate newsize none, s.used, s.used⟩

/-- CPython `set.add` of a nonnegative integer key. -/
def pyInsert (s : PySet) (k : ℕ) : PySet :=
  let mask := s.tab.length - 1
  let r := probeSlot s.tab mask k (k + s.tab.length + 64) (k % s.tab.length) k
  if r.2 then s
  else
    let s' : PySet := ⟨s.tab.set r.1 (some k), s.fill + 1, s.used + 1⟩
    if s'.fill * 5 < mask * 3 then s'
    else pyResize s' (if s'.used > 50000 then s'.used * 2 else s'.used * 4)

/-- `list(adj[h])`: permanent neighbours of `h` in the iteration order of the Python set. -/
def hubNbrs (p : Params) (h : Fin p.n) : List (Fin p.n) :=
  let seq : List ℕ := (List.finRange p.nP).filterMap
    (fun e => if p.pu e = h then some (p.pv e).val
              else if p.pv e = h then some (p.pu e).val else none)
  let s := seq.foldl pyInsert pySetEmpty
  (s.tab.filterMap id).filterMap (fun k => if hk : k < p.n then some ⟨k, hk⟩ else none)

open Classical in
/-- Greedy pairing of the list `l`, with `used` the nodes already paired, as in the Python loop. -/
noncomputable def pairsAux (p : Params) : List (Fin p.n) → List (Fin p.n) → List (Fin p.n × Fin p.n)
  | [], _ => []
  | a :: t, used =>
    if a ∈ used then pairsAux p t used
    else
      match t.find? (fun b => decide (b ∉ used ∧ permAdj p a b)) with
      | none => pairsAux p t used
      | some b => (a, b) :: pairsAux p t (a :: b :: used)

/-- Greedy list of disjoint permanent edges inside the permanent neighbourhood of `h` (in Python set order). -/
noncomputable def hubPairs (p : Params) (h : Fin p.n) : List (Fin p.n × Fin p.n) :=
  pairsAux p (hubNbrs p h) []

/-- The hub `h` yields at least 6 disjoint pairs, so a constraint is generated for it. -/
def hubHasSix (p : Params) (h : Fin p.n) : Prop :=
  6 ≤ (hubPairs p h).length

open Classical in
/-- The cut: for each hub with 6 pairs, among the first 50 such hubs, sum over R plus 6 x_h is at most 6. -/
noncomputable def Cut (p : Params) (v : Vars p) : Prop :=
  ∀ h : Fin p.n, hubHasSix p h →
    (Finset.univ.filter (fun g : Fin p.n => g < h ∧ hubHasSix p g)).card < 50 →
      (((hubPairs p h).take 6).map (fun q => v.x q.1 + v.x q.2)).sum + 6 * v.x h ≤ 6

private lemma set_inv (Q : ℕ → Prop) (tab : List (Option ℕ)) (i k : ℕ) (hk : Q k)
    (hs : ∀ j, some j ∈ tab → Q j) : ∀ j, some j ∈ tab.set i (some k) → Q j := by
  intro j hj
  rcases List.mem_or_eq_of_mem_set hj with h | h
  · exact hs j h
  · have : j = k := by simpa using h
    subst this; exact hk

private lemma resize_inv (Q : ℕ → Prop) (newsize mask : ℕ) (l : List (Option ℕ)) :
    ∀ acc : PySet, (∀ k, some k ∈ acc.tab → Q k) → (∀ k, some k ∈ l → Q k) →
    ∀ k, some k ∈ (l.foldl
      (fun acc o =>
      match o with
      | none => acc
      | some k =>
        let r := probeSlot acc.tab mask k (k + newsize + 64) (k % newsize) k
        { acc with tab := acc.tab.set r.1 (some k) }) acc).tab → Q k := by
  induction l with
  | nil => intro acc h1 _; simpa using h1
  | cons o t ih =>
    intro acc h1 h2
    apply ih
    · cases o with
      | none => simpa using h1
      | some j =>
        exact set_inv Q _ _ _ (h2 j (by simp)) h1
    · intro k hk; exact h2 k (by simp [hk])

private lemma insert_inv (Q : ℕ → Prop) (s : PySet) (k : ℕ) (hk : Q k)
    (hs : ∀ j, some j ∈ s.tab → Q j) : ∀ j, some j ∈ (pyInsert s k).tab → Q j := by
  unfold pyInsert
  simp only
  split_ifs with h1 h2
  · exact hs
  · exact set_inv Q _ _ _ hk hs
  all_goals
    have h3 := set_inv Q s.tab (probeSlot s.tab (s.tab.length - 1) k (k + s.tab.length + 64) (k % s.tab.length) k).1 k hk hs
    unfold pyResize
    simp only
    apply resize_inv Q
    · intro j hj
      simp at hj
    · exact h3

private lemma nbrs_adj (p : Params) (h a : Fin p.n) (ha : a ∈ hubNbrs p h) : permAdj p h a := by
  unfold hubNbrs at ha
  simp only at ha
  set seq : List ℕ := (List.finRange p.nP).filterMap
    (fun e => if p.pu e = h then some (p.pv e).val
              else if p.pv e = h then some (p.pu e).val else none) with hseq
  have key : ∀ l : List ℕ, (∀ k, k ∈ l → k ∈ seq) →
      ∀ s : PySet, (∀ k, some k ∈ s.tab → k ∈ seq) →
      ∀ k, some k ∈ (l.foldl pyInsert s).tab → k ∈ seq := by
    intro l
    induction l with
    | nil => intro _ s hs; simpa using hs
    | cons b t ih =>
      intro h1 s hs
      apply ih (fun k hk => h1 k (by simp [hk]))
      exact insert_inv _ s b (h1 b (by simp)) hs
  have hmem : ∀ k, some k ∈ (seq.foldl pyInsert pySetEmpty).tab → k ∈ seq :=
    key seq (fun k hk => hk) pySetEmpty (by intro k hk; simp [pySetEmpty] at hk)
  rw [List.mem_filterMap] at ha
  obtain ⟨k, hk, hka⟩ := ha
  rw [List.mem_filterMap] at hk
  obtain ⟨o, ho, hoo⟩ := hk
  subst hoo
  have hk2 : k ∈ seq := hmem k ho
  split_ifs at hka with hlt
  simp only [Option.some.injEq] at hka
  subst hka
  rw [hseq, List.mem_filterMap] at hk2
  obtain ⟨e, _, he⟩ := hk2
  split_ifs at he with h1 h2
  · simp only [Option.some.injEq] at he
    have : p.pv e = ⟨k, hlt⟩ := Fin.ext he
    exact ⟨e, Or.inl ⟨h1, this⟩⟩
  · simp only [Option.some.injEq] at he
    have : p.pu e = ⟨k, hlt⟩ := Fin.ext he
    exact ⟨e, Or.inr ⟨this, h2⟩⟩

open Classical in
private lemma pairs_aux (p : Params) (h : Fin p.n) : ∀ (l used : List (Fin p.n)),
    (∀ a ∈ l, permAdj p h a) → ∀ q ∈ pairsAux p l used,
      permAdj p q.1 q.2 ∧ permAdj p h q.1 ∧ permAdj p h q.2 := by
  intro l
  induction l with
  | nil => intro used _ q hq; simp [pairsAux] at hq
  | cons a t ih =>
    intro used hl q hq
    have ht : ∀ b ∈ t, permAdj p h b := fun b hb => hl b (by simp [hb])
    unfold pairsAux at hq
    by_cases hau : a ∈ used
    · rw [if_pos hau] at hq
      exact ih used ht q hq
    · rw [if_neg hau] at hq
      cases hf : t.find? (fun b => decide (b ∉ used ∧ permAdj p a b)) with
      | none => rw [hf] at hq; exact ih used ht q hq
      | some b =>
        rw [hf] at hq
        simp only [List.mem_cons] at hq
        rcases hq with hq | hq
        · subst hq
          have hb := List.find?_some hf
          have hbm := List.mem_of_find?_eq_some hf
          simp only [decide_eq_true_eq] at hb
          exact ⟨hb.2, hl a (by simp), ht b hbm⟩
        · exact ih _ ht q hq

private lemma adj_le (p : Params) (v : Vars p) (hf : Feasible p v) (a b : Fin p.n)
    (hab : permAdj p a b) : v.x a + v.x b ≤ 1 := by
  obtain ⟨e, he | he⟩ := hab
  · have := hf.hperm e; rw [he.1, he.2] at this; exact this
  · have := hf.hperm e; rw [he.1, he.2] at this; linarith

private lemma list_sum_le (p : Params) (v : Vars p) (hf : Feasible p v) (L : List (Fin p.n × Fin p.n))
    (c : ℤ) (hc : ∀ q ∈ L, v.x q.1 + v.x q.2 ≤ c) :
    (L.map (fun q => v.x q.1 + v.x q.2)).sum ≤ L.length * c := by
  induction L with
  | nil => simp
  | cons q t ih =>
    have := hc q (by simp)
    have := ih (fun r hr => hc r (by simp [hr]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    linarith

theorem cut_valid : formulation.ValidCut Cut := by
  intro p v hf
  intro h hh _
  have hpairs := pairs_aux p h (hubNbrs p h) [] (fun a ha => nbrs_adj p h a ha)
  have hle : ((hubPairs p h).take 6).length = 6 := by
    simp only [List.length_take]
    have : 6 ≤ (hubPairs p h).length := hh
    omega
  have hmem : ∀ q ∈ (hubPairs p h).take 6, q ∈ hubPairs p h := fun q hq => List.mem_of_mem_take hq
  have hxh := hf.hx_bin h
  rcases hxh with h0 | h1
  · have := list_sum_le p v hf ((hubPairs p h).take 6) 1
      (fun q hq => adj_le p v hf _ _ (hpairs q (hmem q hq)).1)
    rw [hle] at this
    rw [h0]; simp at this ⊢; linarith
  · have := list_sum_le p v hf ((hubPairs p h).take 6) 0 (fun q hq => by
      obtain ⟨_, h1', h2'⟩ := hpairs q (hmem q hq)
      have a1 := adj_le p v hf _ _ h1'
      have a2 := adj_le p v hf _ _ h2'
      have b1 := (hf.hx_bin q.1); have b2 := hf.hx_bin q.2
      rw [h1] at a1 a2
      omega)
    rw [hle] at this
    rw [h1]; simp at this ⊢; linarith
