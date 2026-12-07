/- LIBRARY LABELS
name:       tsp_opus_quetzal_20261123_154250_sonnet_agent
claim:      safe
problem:    tsp
python:     tsp_opus_quetzal_20261123_154250_sonnet_agent.py   (the cut's Python code and idea, next to this file)
idea:       This cut works from the LP side instead of the 1‑tree side. I solve a separate, cheap auxiliary LP: the assignment relaxation plus subtour‑elimination constraints (SECs) found by exact separation. Each round I first take connected components of the support graph. If the support is connected, I run Stoer–Wagner min‑cut on the symmetrised flow w_ij = x_ij + x_ji and keep every phase cut with w(δ(S))...
families:   depot position bounds; reduced-cost fixing; subtour on node sets; degree rows
labels:     Desrochers–Laporte lifted MTZ bounds; reduced-cost variable fixing (arc elimination by LP reduced cost gap); subtour elimination on node sets (binding SECs restricted to non-eliminated arcs); assignment relaxation with SEC cutting planes
techniques: Farkas lemma for finite families of vectors by induction on the generating set; KKT / LP optimality conditions via compactness (minimizer of linear objective on a compact polytope) and a Farkas separation argument; small-step lemma: a feasible direction keeps inequalities eventually valid for small t > 0; a row-sum-one binary matrix has exactly one successor per city (sum of binaries equal to 1 has one nonzero term); successor map of a feasible tour is injective hence a permutation; tour from the heuristic gives an upper bound UB; arcs with reduced cost above UB - LB are not in any better solution; LP duality bound: cost of any assignment ≥ LB + sum of reduced costs of used arcs; MTZ positions strictly increase along the tour, so depot-adjacent arcs force u bounds
summary:    The cut adds Desrochers–Laporte bounds on the MTZ position variables, sets to zero the sum of arcs whose auxiliary-LP reduced cost exceeds the gap UB - LB (plus tolerance), and adds binding subtour elimination rows over the remaining arcs. The proof derives KKT multipliers for the auxiliary LP from Farkas' lemma and compactness, then shows any tour better than the heuristic tour cannot use an eliminated arc by a reduced-cost/duality bound, while the DL bounds and binding SECs hold for an optimal tour built from its successor permutation.
lines:      1166 (proof part 1096)
prover:     sonnet agent   source: tsp_opus_quetzal_20261123_154250_sonnet_agent   added: 2026-12-05
lemmas:
  def inArcs {p : Params} (S : Finset (Fin p.n)) : Finset (Fin p.n × Fin p.n)
  def arcsIn {p : Params} (S : Finset (Fin p.n)) (E : Finset (Fin p.n × Fin p.n))
  def AuxSpec (p : Params) (G : Finset (Finset (Fin p.n))) (y : Fin p.n → Fin p.n → ℝ)
  def AuxEF (p : Params) (EF : Finset (Fin p.n × Fin p.n) × Finset (Finset (Fin p.n))) : Prop
  def Cut (p : Params) (v : Vars p) : Prop
  lemma farkas_aux {ι Γ : Type*} [Fintype ι] [DecidableEq Γ] (s : Finset Γ)
  lemma farkas {ι Γ : Type*} [Fintype ι] [Fintype Γ] (v : Γ → ι → ℝ) (c : ι → ℝ)
  lemma small_step (s m : ℝ) (hs : 0 ≤ s) (hm : s = 0 → m ≤ 0)
  lemma kkt {ι κ θ : Type*} [Fintype ι] [Fintype κ] [Fintype θ]
  lemma eq_zero_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
  lemma ex_one (h : Feasible p v) (i : Fin p.n) : ∃ j, v.x i j = 1
  lemma x_nxt (h : Feasible p v) (i : Fin p.n) : v.x i (nxt h i) = 1
  lemma x_eq (h : Feasible p v) (i j : Fin p.n)
  lemma nxt_ne (h : Feasible p v) (i : Fin p.n) : nxt h i ≠ i
  lemma nxt_inj (h : Feasible p v) : Function.Injective (nxt h)
  lemma nxt_bij (h : Feasible p v) : Function.Bijective (nxt h)
  lemma tele (h : Feasible p v)
  lemma u_nxt (h : Feasible p v) {i : Fin p.n} (hi : nxt h i ≠ depot p)
  lemma u_last (h : Feasible p v) {i : Fin p.n} (hi : nxt h i = depot p)
  lemma closed_card (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
  lemma inner_sum (h : Feasible p v) (S : Finset (Fin p.n)) (a : Fin p.n)
  lemma dfj (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
  def gap (p : Params) (v : Vars p) (i j : Fin p.n) : ℤ
  lemma gap_nonneg (h : Feasible p v) (i j : Fin p.n)
  lemma gap_sum (h : Feasible p v)
  lemma gap_zero (h : Feasible p v) (i j : Fin p.n)
  lemma after_depot (h : Feasible p v) (i : Fin p.n)
  lemma before_depot (h : Feasible p v) (i : Fin p.n)
  lemma tourOf (p : Params) (τ : Equiv.Perm (Fin p.n)) (hc : τ.IsCycle)
  lemma mem_inArcs {p : Params} (S : Finset (Fin p.n)) (a : Fin p.n × Fin p.n)
  lemma sum_inArcs {p : Params} (S : Finset (Fin p.n)) (f : Fin p.n → Fin p.n → ℝ)
  lemma sec_all (p : Params) (y : Fin p.n → Fin p.n → ℝ)
  lemma lp_dot_row {p : Params} (i : Fin p.n) (w : Fin p.n → Fin p.n → ℝ)
  lemma lp_dot_col {p : Params} (j : Fin p.n) (w : Fin p.n → Fin p.n → ℝ)
  lemma lp_dot_gm {p : Params} (S : Finset (Fin p.n)) (w : Fin p.n → Fin p.n → ℝ)
  lemma sum_erase_ite {p : Params} (S : Finset (Fin p.n)) (i : Fin p.n)
  lemma auxEF_exists (p : Params) : ∃ EF, AuxEF p EF
  lemma dfj_real {p : Params} {v : Vars p} (hv : Feasible p v) (S : Finset (Fin p.n))
  lemma x_row {p : Params} {v : Vars p} (hv : Feasible p v) (i : Fin p.n)
  lemma x_col {p : Params} {v : Vars p} (hv : Feasible p v) (j : Fin p.n)
  lemma row_ite {p : Params} (Z : Fin p.n → Fin p.n → ℝ)
  lemma col_ite {p : Params} (Z : Fin p.n → Fin p.n → ℝ)
  lemma obj_eq (p : Params) (v : Vars p) (hv : Feasible p v)
  lemma dual_identity (p : Params) (G : Finset (Finset (Fin p.n))) (π σ : Fin p.n → ℝ)
  lemma weak_duality (p : Params) (G : Finset (Finset (Fin p.n))) (y : Fin p.n → Fin p.n → ℝ)
  lemma exists_min (p : Params) (x : Vars p) (hx : Feasible p x)
  theorem cut_safe : formulation.SafeCut Cut
END LIBRARY LABELS -/

import Mathlib.Tactic
import EvoCut.Problems.Tsp

open BigOperators Finset

namespace EvoCut.Tsp.CutProof

/-- Arcs (i, j) with i ≠ j inside S. -/
def inArcs {p : Params} (S : Finset (Fin p.n)) : Finset (Fin p.n × Fin p.n) :=
  (S ×ˢ S).filter (fun a => a.1 ≠ a.2)

/-- Arcs (i, j) with i ≠ j inside S that are not in the eliminated set E. -/
def arcsIn {p : Params} (S : Finset (Fin p.n)) (E : Finset (Fin p.n × Fin p.n)) :
    Finset (Fin p.n × Fin p.n) :=
  (inArcs S).filter (fun a => a ∉ E)

/-- Reduced cost of arc (i, j) in the auxiliary LP (assignment rows plus the SECs in G). -/
noncomputable def auxRC (p : Params) (G : Finset (Finset (Fin p.n)))
    (π σ : Fin p.n → ℝ) (μ : Finset (Fin p.n) → ℝ) (i j : Fin p.n) : ℝ :=
  p.c i j - π i - σ j - ∑ S ∈ G.filter (fun S => i ∈ S ∧ j ∈ S), μ S

/-- (y, π, σ, μ) is a primal-dual optimal pair of the auxiliary LP (assignment relaxation with
the SECs in G) and y violates no SEC of size in [2, n-2], i.e. the SEC-separation loop has ended. -/
def AuxSpec (p : Params) (G : Finset (Finset (Fin p.n))) (y : Fin p.n → Fin p.n → ℝ)
    (π σ : Fin p.n → ℝ) (μ : Finset (Fin p.n) → ℝ) : Prop :=
  (∀ S ∈ G, 2 ≤ S.card ∧ S.card ≤ p.n - 2 ∧ S.card ≤ p.n - S.card) ∧
  (∀ i j, i ≠ j → 0 ≤ y i j ∧ y i j ≤ 1) ∧
  (∀ i, ∑ j ∈ univ.filter (fun j => j ≠ i), y i j = 1) ∧
  (∀ i, ∑ j ∈ univ.filter (fun j => j ≠ i), y j i = 1) ∧
  (∀ S ∈ G, ∑ a ∈ inArcs S, y a.1 a.2 ≤ (S.card : ℝ) - 1) ∧
  (∀ S : Finset (Fin p.n), 2 ≤ S.card → S.card ≤ p.n - 2 →
      ∑ a ∈ inArcs S, y a.1 a.2 ≤ (S.card : ℝ) - 1) ∧
  (∀ S ∈ G, μ S ≤ 0 ∧ (μ S ≠ 0 → ∑ a ∈ inArcs S, y a.1 a.2 = (S.card : ℝ) - 1)) ∧
  (∀ S, S ∉ G → μ S = 0) ∧
  (∀ i j, i ≠ j →
      (y i j = 0 → 0 ≤ auxRC p G π σ μ i j) ∧
      (y i j = 1 → auxRC p G π σ μ i j ≤ 0) ∧
      (0 < y i j → y i j < 1 → auxRC p G π σ μ i j = 0))

/-- The data (E, F) the Python code derives from the auxiliary LP and the tour heuristic:
UB is the cost of a Hamiltonian cycle, LB the LP value, E the arcs with reduced cost above
UB - LB + tol, F the SECs of the final LP that are binding. -/
def AuxEF (p : Params) (EF : Finset (Fin p.n × Fin p.n) × Finset (Finset (Fin p.n))) : Prop :=
  ∃ (G : Finset (Finset (Fin p.n))) (y : Fin p.n → Fin p.n → ℝ) (π σ : Fin p.n → ℝ)
    (μ : Finset (Fin p.n) → ℝ) (τ : Equiv.Perm (Fin p.n)),
    AuxSpec p G y π σ μ ∧ τ.IsCycle ∧ τ.support = univ ∧
    EF.1 = (univ.filter (fun a : Fin p.n × Fin p.n =>
      a.1 ≠ a.2 ∧
      (∑ k : Fin p.n, p.c k (τ k)) - (∑ a ∈ inArcs (univ : Finset (Fin p.n)), p.c a.1 a.2 * y a.1 a.2)
        + (1e-5 * |∑ k : Fin p.n, p.c k (τ k)| + 1e-6)
        < auxRC p G π σ μ a.1 a.2)) ∧
    EF.2 = G.filter (fun S => ∑ a ∈ inArcs S, y a.1 a.2 = (S.card : ℝ) - 1)

/-- The pair (E, F) computed by the Python code (chosen as a pair satisfying `AuxEF`). -/
noncomputable def auxEF (p : Params) :
    Finset (Fin p.n × Fin p.n) × Finset (Finset (Fin p.n)) :=
  Classical.epsilon (AuxEF p)

/-- The Python cut: Desrochers–Laporte bounds on u for all cities i ≠ depot; for n ≥ 5 the
reduced-cost row (sum of x over E = 0) and the binding SEC rows over arcs outside E. -/
def Cut (p : Params) (v : Vars p) : Prop :=
  (∀ i : Fin p.n, i ≠ depot p →
      v.u i ≤ (p.n : ℤ) - ((p.n : ℤ) - 2) * v.x (depot p) i ∧
      2 + ((p.n : ℤ) - 2) * v.x i (depot p) ≤ v.u i) ∧
  (5 ≤ p.n →
    (∑ a ∈ (auxEF p).1, v.x a.1 a.2 = 0) ∧
    ∀ S ∈ (auxEF p).2,
      (((S.card : ℤ) - 1 < ((arcsIn S (auxEF p).1).card : ℤ)) →
        ∑ a ∈ arcsIn S (auxEF p).1, v.x a.1 a.2 ≤ (S.card : ℤ) - 1))

section Farkas

open Matrix

private lemma farkas_aux {ι Γ : Type*} [Fintype ι] [DecidableEq Γ] (s : Finset Γ) :
    ∀ (v : Γ → ι → ℝ) (c : ι → ℝ),
      (∃ l : Γ → ℝ, (∀ g, 0 ≤ l g) ∧ c = ∑ g ∈ s, l g • v g) ∨
      (∃ d : ι → ℝ, (∀ g ∈ s, 0 ≤ d ⬝ᵥ v g) ∧ d ⬝ᵥ c < 0) := by
  induction s using Finset.induction_on with
  | empty =>
    intro v c
    by_cases hc : c = 0
    · left; exact ⟨fun _ => 0, fun _ => le_rfl, by simp [hc]⟩
    · right
      refine ⟨-c, by simp, ?_⟩
      rw [neg_dotProduct, neg_lt_zero]
      obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
        by_contra hh; push_neg at hh; exact hc (funext hh)
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
        ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  | insert g s hg ih =>
    intro v c
    rcases ih v c with ⟨l, hl, hc⟩ | ⟨d, hd, hdc⟩
    · left
      refine ⟨Function.update l g 0, fun x => ?_, ?_⟩
      · by_cases hx : x = g
        · subst hx; simp
        · rw [Function.update_of_ne hx]; exact hl x
      · rw [Finset.sum_insert hg, hc]
        simp only [Function.update_self, zero_smul, zero_add]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [Function.update_of_ne (fun e => hg (by rw [← e]; exact hx))]
    · by_cases hdg : 0 ≤ d ⬝ᵥ v g
      · right
        exact ⟨d, fun γ hγ => (Finset.mem_insert.1 hγ).elim (fun e => by rw [e]; exact hdg) (hd γ), hdc⟩
      · push_neg at hdg
        set k := d ⬝ᵥ v g with hk
        have hk0 : k ≠ 0 := hdg.ne
        rcases ih (fun γ => v γ - ((d ⬝ᵥ v γ) / k) • v g) (c - ((d ⬝ᵥ c) / k) • v g) with
          ⟨l', hl', hc'⟩ | ⟨d', hd', hdc'⟩
        · left
          have hnum : d ⬝ᵥ c - ∑ γ ∈ s, l' γ * (d ⬝ᵥ v γ) < 0 := by
            have : 0 ≤ ∑ γ ∈ s, l' γ * (d ⬝ᵥ v γ) :=
              Finset.sum_nonneg (fun γ hγ => mul_nonneg (hl' γ) (hd γ hγ))
            linarith
          refine ⟨Function.update l' g ((d ⬝ᵥ c - ∑ γ ∈ s, l' γ * (d ⬝ᵥ v γ)) / k),
            fun x => ?_, ?_⟩
          · by_cases hx : x = g
            · subst hx; simp only [Function.update_self]
              exact div_nonneg_of_nonpos hnum.le hdg.le
            · rw [Function.update_of_ne hx]; exact hl' x
          · rw [Finset.sum_insert hg]
            have e1 : ∑ γ ∈ s, Function.update l' g
                ((d ⬝ᵥ c - ∑ γ ∈ s, l' γ * (d ⬝ᵥ v γ)) / k) γ • v γ =
                ∑ γ ∈ s, l' γ • v γ :=
              Finset.sum_congr rfl (fun x hx => by
                rw [Function.update_of_ne (fun e => hg (by rw [← e]; exact hx))])
            rw [e1, Function.update_self]
            funext a
            have h2 := congrFun hc' a
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h2 ⊢
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
            have e3 : ∑ γ ∈ s, l' γ * (v γ a - d ⬝ᵥ v γ / k * v g a) =
                ∑ γ ∈ s, l' γ * v γ a - (∑ γ ∈ s, l' γ * (d ⬝ᵥ v γ)) / k * v g a := by
              rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl (fun x _ => by ring)
            rw [e3] at h2
            have : c a = ∑ γ ∈ s, l' γ * v γ a +
                (d ⬝ᵥ c - ∑ γ ∈ s, l' γ * (d ⬝ᵥ v γ)) / k * v g a := by
              have : c a = (c a - d ⬝ᵥ c / k * v g a) + d ⬝ᵥ c / k * v g a := by ring
              rw [this, h2]; ring
            rw [this]; ring
        · right
          refine ⟨d' - ((d' ⬝ᵥ v g) / k) • d, fun γ hγ => ?_, ?_⟩
          · rcases Finset.mem_insert.1 hγ with e | e
            · subst e
              rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, ← hk]
              field_simp; simp
            · have := hd' γ e
              simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
              rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
              linarith [this, show d ⬝ᵥ v γ / k * d' ⬝ᵥ v g = d' ⬝ᵥ v g / k * d ⬝ᵥ v γ by ring]
          · simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hdc'
            rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
            linarith [hdc', show d ⬝ᵥ c / k * d' ⬝ᵥ v g = d' ⬝ᵥ v g / k * d ⬝ᵥ c by ring]

private lemma farkas {ι Γ : Type*} [Fintype ι] [Fintype Γ] (v : Γ → ι → ℝ) (c : ι → ℝ) :
    (∃ l : Γ → ℝ, (∀ g, 0 ≤ l g) ∧ c = ∑ g, l g • v g) ∨
    (∃ d : ι → ℝ, (∀ g, 0 ≤ d ⬝ᵥ v g) ∧ d ⬝ᵥ c < 0) := by
  classical
  rcases farkas_aux Finset.univ v c with h | ⟨d, hd, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨d, fun g => hd g (Finset.mem_univ _), h⟩

end Farkas

section KKT

open Matrix Filter Topology

private lemma small_step (s m : ℝ) (hs : 0 ≤ s) (hm : s = 0 → m ≤ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t * m ≤ s := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  rcases hs.eq_or_lt with h0 | hpos'
  · filter_upwards [hpos] with t ht
    rw [← h0]; have := hm h0.symm; nlinarith
  · have hb : 0 < s / (|m| + 1) := div_pos hpos' (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    have h1 : t < s / (|m| + 1) := ht.2
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 : t * m ≤ t * |m| := mul_le_mul_of_nonneg_left (le_abs_self m) ht.1.le
    have h3 : t * (|m| + 1) = t * |m| + t := by ring
    linarith [ht.1]

private lemma kkt {ι κ θ : Type*} [Fintype ι] [Fintype κ] [Fintype θ]
    (A : κ → ι → ℝ) (b : κ → ℝ) (Gm : θ → ι → ℝ) (h : θ → ℝ) (lo hi c : ι → ℝ)
    (hfe : ∃ y0 : ι → ℝ, (∀ k, A k ⬝ᵥ y0 = b k) ∧ (∀ t, Gm t ⬝ᵥ y0 ≤ h t) ∧
       ∀ a, lo a ≤ y0 a ∧ y0 a ≤ hi a) :
    ∃ y : ι → ℝ, (∀ k, A k ⬝ᵥ y = b k) ∧ (∀ t, Gm t ⬝ᵥ y ≤ h t) ∧
      (∀ a, lo a ≤ y a ∧ y a ≤ hi a) ∧
    ∃ (α : κ → ℝ) (μ : θ → ℝ), (∀ t, μ t ≤ 0 ∧ (μ t ≠ 0 → Gm t ⬝ᵥ y = h t)) ∧
      ∀ a, lo a < hi a →
        (y a = lo a → 0 ≤ c a - ∑ k, α k * A k a - ∑ t, μ t * Gm t a) ∧
        (y a = hi a → c a - ∑ k, α k * A k a - ∑ t, μ t * Gm t a ≤ 0) ∧
        (lo a < y a → y a < hi a → c a - ∑ k, α k * A k a - ∑ t, μ t * Gm t a = 0) := by
  classical
  have hcont : ∀ w : ι → ℝ, Continuous fun y : ι → ℝ => w ⬝ᵥ y := fun w => by
    unfold dotProduct; fun_prop
  set K : Set (ι → ℝ) := {y | (∀ k, A k ⬝ᵥ y = b k) ∧ (∀ t, Gm t ⬝ᵥ y ≤ h t) ∧
      ∀ a, lo a ≤ y a ∧ y a ≤ hi a} with hKdef
  have hKclosed : IsClosed K := by
    have h1 : IsClosed {y : ι → ℝ | ∀ k, A k ⬝ᵥ y = b k} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun k => isClosed_eq (hcont _) continuous_const
    have h2 : IsClosed {y : ι → ℝ | ∀ t, Gm t ⬝ᵥ y ≤ h t} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun k => isClosed_le (hcont _) continuous_const
    have h3 : IsClosed {y : ι → ℝ | ∀ a, lo a ≤ y a ∧ y a ≤ hi a} := by
      simp only [Set.setOf_forall, Set.setOf_and]
      exact isClosed_iInter fun a => (isClosed_le continuous_const (continuous_apply a)).inter
        (isClosed_le (continuous_apply a) continuous_const)
    exact h1.inter (h2.inter h3)
  have hKcomp : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi (fun a => isCompact_Icc (a := lo a)
      (b := hi a))) hKclosed ?_
    intro y hy a _
    exact hy.2.2 a
  obtain ⟨y0, hy0⟩ := hfe
  obtain ⟨y, hyK, hmin⟩ := hKcomp.exists_isMinOn ⟨y0, hy0⟩ (hcont c).continuousOn
  have hmin' : ∀ z ∈ K, c ⬝ᵥ y ≤ c ⬝ᵥ z := fun z hz => hmin hz
  obtain ⟨hyA, hyG, hyB⟩ := hyK
  refine ⟨y, hyA, hyG, hyB, ?_⟩
  let v : (κ ⊕ κ ⊕ θ ⊕ ι ⊕ ι) → ι → ℝ :=
    Sum.elim A (Sum.elim (fun k => -A k) (Sum.elim
      (fun t => if Gm t ⬝ᵥ y = h t then -Gm t else 0)
      (Sum.elim (fun a => if y a = lo a then Pi.single a 1 else 0)
        (fun a => if y a = hi a then -Pi.single a 1 else 0))))
  rcases farkas v c with ⟨l, hl, hc⟩ | ⟨d, hd, hdc⟩
  · -- the multipliers
    refine ⟨fun k => l (Sum.inl k) - l (Sum.inr (Sum.inl k)),
      fun t => if Gm t ⬝ᵥ y = h t then - l (Sum.inr (Sum.inr (Sum.inl t))) else 0, ?_, ?_⟩
    · intro t
      by_cases ht : Gm t ⬝ᵥ y = h t
      · simp only [ht, if_true]
        refine ⟨by linarith [hl (Sum.inr (Sum.inr (Sum.inl t)))], fun _ => trivial⟩
      · simp [ht]
    · have hrc : ∀ a, c a - ∑ k, (l (Sum.inl k) - l (Sum.inr (Sum.inl k))) * A k a -
          ∑ t, (if Gm t ⬝ᵥ y = h t then - l (Sum.inr (Sum.inr (Sum.inl t))) else 0) * Gm t a
          = (if y a = lo a then l (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) else 0) -
            (if y a = hi a then l (Sum.inr (Sum.inr (Sum.inr (Sum.inr a)))) else 0) := by
        intro a
        have h1 := congrFun hc a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
          v, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply] at h1
        have e1 : ∀ t, (if Gm t ⬝ᵥ y = h t then - l (Sum.inr (Sum.inr (Sum.inl t))) else 0)
            * Gm t a = l (Sum.inr (Sum.inr (Sum.inl t))) *
              (if Gm t ⬝ᵥ y = h t then -Gm t else 0) a := by
          intro t; split_ifs <;> simp
        have e2 : ∑ b, l (Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))) *
            (if y b = lo b then (Pi.single b 1 : ι → ℝ) else 0) a =
            if y a = lo a then l (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) else 0 := by
          rw [Finset.sum_eq_single a]
          · split_ifs <;> simp
          · intro b _ hb
            split_ifs <;> simp [Pi.single_apply, Ne.symm hb]
          · simp
        have e3 : ∑ b, l (Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))) *
            (if y b = hi b then -(Pi.single b 1 : ι → ℝ) else 0) a =
            -(if y a = hi a then l (Sum.inr (Sum.inr (Sum.inr (Sum.inr a)))) else 0) := by
          rw [Finset.sum_eq_single a]
          · split_ifs <;> simp
          · intro b _ hb
            split_ifs <;> simp [Pi.single_apply, Ne.symm hb]
          · simp
        rw [Finset.sum_congr rfl (fun t _ => e1 t)]
        simp only [Finset.sum_sub_distrib, sub_mul]
        have e4 : ∑ k, l (Sum.inr (Sum.inl k)) * (-A k a) =
            - ∑ k, l (Sum.inr (Sum.inl k)) * A k a := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [e4, e2, e3] at h1
        linarith
      intro a hlt
      rw [hrc a]
      have l1 := hl (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
      have l2 := hl (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))
      refine ⟨fun hy => ?_, fun hy => ?_, fun h1 h2 => ?_⟩
      · rw [if_pos hy, if_neg (by rw [hy]; exact hlt.ne)]; linarith
      · rw [if_pos hy, if_neg (by rw [hy]; exact hlt.ne')]; linarith
      · rw [if_neg h1.ne', if_neg h2.ne]; simp
  · exfalso
    have hdA : ∀ k, A k ⬝ᵥ d = 0 := by
      intro k
      have h1 := hd (Sum.inl k)
      have h2 := hd (Sum.inr (Sum.inl k))
      simp only [v, Sum.elim_inl, Sum.elim_inr, dotProduct_neg] at h1 h2
      rw [dotProduct_comm d (A k)] at h1 h2
      linarith
    have hdG : ∀ t, Gm t ⬝ᵥ y = h t → Gm t ⬝ᵥ d ≤ 0 := by
      intro t ht
      have h1 := hd (Sum.inr (Sum.inr (Sum.inl t)))
      simp only [v, Sum.elim_inl, Sum.elim_inr, ht, if_true, dotProduct_neg] at h1
      rw [dotProduct_comm] at h1
      linarith
    have hdlo : ∀ a, y a = lo a → 0 ≤ d a := by
      intro a ha
      have h1 := hd (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
      simpa [v, ha] using h1
    have hdhi : ∀ a, y a = hi a → d a ≤ 0 := by
      intro a ha
      have h1 := hd (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))
      simpa [v, ha] using h1
    have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ (∀ t', t * (Gm t' ⬝ᵥ d) ≤ h t' - Gm t' ⬝ᵥ y) ∧
        (∀ a, t * (-d a) ≤ y a - lo a) ∧ (∀ a, t * d a ≤ hi a - y a) := by
      have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      refine hp.and ?_
      refine Filter.Eventually.and (Filter.eventually_all.2 fun t' => ?_)
        (Filter.Eventually.and (Filter.eventually_all.2 fun a => ?_)
          (Filter.eventually_all.2 fun a => ?_))
      · exact small_step _ _ (by linarith [hyG t']) (fun hs => hdG t' (by linarith [hyG t']))
      · exact small_step _ _ (by linarith [(hyB a).1]) (fun hs => by
          have := hdlo a (by linarith); linarith)
      · exact small_step _ _ (by linarith [(hyB a).2]) (fun hs => hdhi a (by linarith))
    obtain ⟨t, ht0, htG, htlo, hthi⟩ := ev.exists
    have hmem : y + t • d ∈ K := by
      refine ⟨fun k => ?_, fun t' => ?_, fun a => ⟨?_, ?_⟩⟩
      · rw [dotProduct_add, dotProduct_smul, hdA k, hyA k]; simp
      · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith [htG t']
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [htlo a]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hthi a]
    have := hmin' _ hmem
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm c d] at this
    nlinarith

end KKT

section Tour

variable {p : Params} {v : Vars p}

private lemma eq_zero_of_sum_one {n : ℕ} {f : Fin n → ℤ} (hbin : ∀ k, f k = 0 ∨ f k = 1)
    (hsum : ∑ k, f k = 1) {a b : Fin n} (hab : a ≠ b) (ha : f a = 1) : f b = 0 := by
  rcases hbin b with hb | hb
  · exact hb
  · exfalso
    have hnn : ∀ k : Fin n, 0 ≤ f k := fun k => by rcases hbin k with h | h <;> omega
    have hle : ∑ k ∈ ({a, b} : Finset (Fin n)), f k ≤ ∑ k, f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hnn k)
    rw [Finset.sum_pair hab] at hle
    omega

private lemma ex_one (h : Feasible p v) (i : Fin p.n) : ∃ j, v.x i j = 1 := by
  by_contra hne
  push_neg at hne
  have h0 : ∑ k, v.x i k = 0 :=
    Finset.sum_eq_zero (fun k _ => (h.hx_bin i k).resolve_right (hne k))
  have := h.hout i
  omega

private noncomputable def nxt (h : Feasible p v) (i : Fin p.n) : Fin p.n := (ex_one h i).choose

private lemma x_nxt (h : Feasible p v) (i : Fin p.n) : v.x i (nxt h i) = 1 :=
  (ex_one h i).choose_spec

private lemma x_eq (h : Feasible p v) (i j : Fin p.n) :
    v.x i j = if j = nxt h i then 1 else 0 := by
  split_ifs with hj
  · rw [hj]; exact x_nxt h i
  · exact eq_zero_of_sum_one (f := fun k => v.x i k) (h.hx_bin i) (h.hout i) (Ne.symm hj)
      (x_nxt h i)

private lemma nxt_ne (h : Feasible p v) (i : Fin p.n) : nxt h i ≠ i := by
  intro e
  have h1 := x_nxt h i
  rw [e, h.hx_self i] at h1
  exact absurd h1 (by norm_num)

private lemma nxt_inj (h : Feasible p v) : Function.Injective (nxt h) := by
  intro i k e
  by_contra hik
  have h1 := x_nxt h i
  have h2 := x_nxt h k
  rw [e] at h1
  have := eq_zero_of_sum_one (f := fun a => v.x a (nxt h k)) (fun a => h.hx_bin a _)
    (h.hin _) hik h1
  simp only at this
  omega

private lemma nxt_bij (h : Feasible p v) : Function.Bijective (nxt h) :=
  (nxt_inj h).bijective_of_finite

private lemma tele (h : Feasible p v) :
    (∀ i, nxt h i ≠ depot p → v.u (nxt h i) = v.u i + 1) ∧
    (∀ i, nxt h i = depot p → v.u i = p.n) := by
  set g : Fin p.n → ℤ := fun i =>
    if nxt h i = depot p then 0 else v.u (nxt h i) - v.u i - 1 with hg
  have gnn : ∀ i, 0 ≤ g i := by
    intro i
    simp only [hg]
    split_ifs with hj
    · exact le_refl _
    · by_cases hi : i = depot p
      · have h2 := h.hu_lo _ hj
        rw [hi] at h2 ⊢; rw [h.hu_depot]; omega
      · have hm := h.hmtz i (nxt h i) hi hj (nxt_ne h i).symm
        rw [x_nxt h i] at hm
        omega
  obtain ⟨i0, hi0⟩ := (nxt_bij h).2 (depot p)
  have hsum : ∑ i, (v.u (nxt h i) - v.u i - 1) = - (p.n : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Fintype.sum_bijective (nxt h) (nxt_bij h) (fun i => v.u (nxt h i)) v.u (fun _ => rfl)]
    simp
  have hsplit : ∀ i, v.u (nxt h i) - v.u i - 1 =
      g i + (if nxt h i = depot p then v.u (nxt h i) - v.u i - 1 else 0) := by
    intro i; simp only [hg]; split_ifs <;> ring
  have hsingle : ∑ i, (if nxt h i = depot p then v.u (nxt h i) - v.u i - 1 else 0) =
      v.u (depot p) - v.u i0 - 1 := by
    rw [Finset.sum_eq_single i0]
    · rw [if_pos hi0, hi0]
    · intro b _ hb
      rw [if_neg]
      intro e
      exact hb (nxt_inj h (e.trans hi0.symm))
    · intro hh; exact absurd (mem_univ _) hh
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib, hsingle,
    h.hu_depot] at hsum
  have hi0d : i0 ≠ depot p := by
    intro e; rw [e] at hi0; exact nxt_ne h _ hi0
  have hhi := h.hu_hi i0 hi0d
  have hgs : 0 ≤ ∑ i, g i := Finset.sum_nonneg (fun i _ => gnn i)
  have hg0 : ∑ i, g i = 0 := by omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => gnn i)).1 hg0
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := hall i (mem_univ _)
    simp only [hg, if_neg hi] at this
    omega
  · have : i = i0 := nxt_inj h (hi.trans hi0.symm)
    rw [this]; omega

private lemma u_nxt (h : Feasible p v) {i : Fin p.n} (hi : nxt h i ≠ depot p) :
    v.u (nxt h i) = v.u i + 1 := (tele h).1 i hi

private lemma u_last (h : Feasible p v) {i : Fin p.n} (hi : nxt h i = depot p) :
    v.u i = p.n := (tele h).2 i hi

private lemma closed_card (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
    (hcl : ∀ a ∈ S, nxt h a ∈ S) : p.n ≤ S.card := by
  obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S v.u hne
  have hD : depot p ∈ S := by
    by_contra hD
    have hk1 := hcl k hkS
    have hne' : nxt h k ≠ depot p := fun e => hD (e ▸ hk1)
    have := hkmax _ hk1
    rw [u_nxt h hne'] at this
    omega
  have hall : ∀ t : ℕ, t < p.n → ∃ a ∈ S, v.u a = (t : ℤ) + 1 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨depot p, hD, by rw [h.hu_depot]; simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨a, haS, hua⟩ := ih (by omega)
      have hna : nxt h a ≠ depot p := by
        intro e; have := u_last h e; omega
      refine ⟨nxt h a, hcl a haS, ?_⟩
      rw [u_nxt h hna, hua]; push_cast; ring
  have hsub : Finset.range p.n ⊆ S.image (fun a => (v.u a - 1).toNat) := by
    intro t ht
    rw [Finset.mem_range] at ht
    obtain ⟨a, haS, hua⟩ := hall t ht
    exact Finset.mem_image.2 ⟨a, haS, by rw [hua]; simp⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa using this

private lemma inner_sum (h : Feasible p v) (S : Finset (Fin p.n)) (a : Fin p.n) :
    ∑ b ∈ S.erase a, v.x a b = if nxt h a ∈ S then 1 else 0 := by
  simp_rw [x_eq h a]
  rw [Finset.sum_ite_eq']
  by_cases hm : nxt h a ∈ S
  · simp [Finset.mem_erase, nxt_ne h a, hm]
  · simp [hm]

private lemma dfj (h : Feasible p v) (S : Finset (Fin p.n)) (hne : S.Nonempty)
    (hlt : S.card < p.n) :
    ∑ a ∈ S, ∑ b ∈ S.erase a, v.x a b ≤ (S.card : ℤ) - 1 := by
  rw [Finset.sum_congr rfl (fun a _ => inner_sum h S a), Finset.sum_boole]
  have hss : S.filter (fun a => nxt h a ∈ S) ⊂ S := by
    refine Finset.filter_ssubset.2 ?_
    by_contra hall
    push_neg at hall
    have := closed_card h S hne hall
    omega
  have := Finset.card_lt_card hss
  have : ((S.filter (fun a => nxt h a ∈ S)).card : ℤ) < S.card := by exact_mod_cast this
  omega

/-- The slack of arc `(i, j)`, shifted by `n` on the arcs that enter the depot. -/
private def gap (p : Params) (v : Vars p) (i j : Fin p.n) : ℤ :=
  v.x i j * (v.u j - v.u i - 1) + (if j = depot p then (p.n : ℤ) * v.x i j else 0)

private lemma gap_nonneg (h : Feasible p v) (i j : Fin p.n) :
    0 ≤ gap p v i j := by
  unfold gap
  by_cases hij : i = j
  · subst hij
    rw [h.hx_self]
    simp
  by_cases hj : j = depot p
  · subst hj
    have := h.hu_hi i hij
    rw [if_pos rfl, h.hu_depot]
    rcases h.hx_bin i (depot p) with a | a <;> rw [a] <;> omega
  · rw [if_neg hj]
    by_cases hi : i = depot p
    · subst hi
      have := h.hu_lo j hj
      rw [h.hu_depot]
      rcases h.hx_bin (depot p) j with a | a <;> rw [a] <;> omega
    · have := h.hmtz i j hi hj hij
      rcases h.hx_bin i j with a | a <;> rw [a] at this ⊢ <;> omega

private lemma gap_sum (h : Feasible p v) :
    ∑ i, ∑ j, gap p v i j = 0 := by
  have hrow : ∀ i, ∑ j, gap p v i j =
      (∑ j, v.x i j * v.u j) - v.u i - 1 + (p.n : ℤ) * v.x i (depot p) := by
    intro i
    have e1 : ∑ j, gap p v i j = ∑ j, v.x i j * v.u j - v.u i * ∑ j, v.x i j
        - ∑ j, v.x i j + ∑ j, (if j = depot p then (p.n : ℤ) * v.x i j else 0) := by
      simp only [gap, sum_add_distrib, mul_sum, ← sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro j _
      ring
    rw [e1, h.hout i, Finset.sum_ite_eq']
    simp
  rw [sum_congr rfl (fun i _ => hrow i)]
  have hswap : ∑ i, ∑ j, v.x i j * v.u j = ∑ j, v.u j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul, h.hin j, one_mul]
  have hd : ∑ i, (p.n : ℤ) * v.x i (depot p) = p.n := by rw [← mul_sum, h.hin, mul_one]
  simp only [sum_add_distrib, sum_sub_distrib, hswap, hd, sum_const, card_univ,
    Fintype.card_fin]
  simp

private lemma gap_zero (h : Feasible p v) (i j : Fin p.n) :
    gap p v i j = 0 := by
  have h0 := gap_sum h
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => gap_nonneg h i j))] at h0
  have h1 := h0 i (mem_univ _)
  rw [sum_eq_zero_iff_of_nonneg (fun j _ => gap_nonneg h i j)] at h1
  exact h1 j (mem_univ _)

private lemma after_depot (h : Feasible p v) (i : Fin p.n)
    (hi : i ≠ depot p) : v.x (depot p) i = 0 ∨ v.u i = 2 := by
  rcases h.hx_bin (depot p) i with a | a
  · exact Or.inl a
  · right
    have := gap_zero h (depot p) i
    unfold gap at this
    rw [if_neg hi, a, h.hu_depot] at this
    omega

private lemma before_depot (h : Feasible p v) (i : Fin p.n)
    (_hi : i ≠ depot p) : v.x i (depot p) = 0 ∨ v.u i = p.n := by
  rcases h.hx_bin i (depot p) with a | a
  · exact Or.inl a
  · right
    have := gap_zero h i (depot p)
    unfold gap at this
    rw [if_pos rfl, a, h.hu_depot] at this
    omega

end Tour

private lemma tourOf (p : Params) (τ : Equiv.Perm (Fin p.n)) (hc : τ.IsCycle)
    (hs : τ.support = Finset.univ) :
    ∃ v : Vars p, Feasible p v ∧ ∀ i j, v.x i j = if j = τ i then 1 else 0 := by
  classical
  have hmv : ∀ i, τ i ≠ i := fun i => by
    have : i ∈ τ.support := by rw [hs]; exact Finset.mem_univ _
    exact Equiv.Perm.mem_support.1 this
  have hord : orderOf τ = p.n := by rw [hc.orderOf, hs]; simp
  have hex : ∀ i, ∃ k, k < p.n ∧ (τ ^ k) (depot p) = i := fun i => by
    have := (hc.sameCycle (hmv (depot p)) (hmv i)).exists_pow_eq'
    rw [hord] at this; exact this
  have hinj : ∀ a b, a < p.n → b < p.n → (τ ^ a) (depot p) = (τ ^ b) (depot p) → a = b := by
    intro a b ha hb hab
    wlog hlt : a ≤ b generalizing a b
    · exact (this b a hb ha hab.symm (by omega)).symm
    by_contra hne
    have hlt' : a < b := lt_of_le_of_ne hlt hne
    have h1 : (τ ^ (b - a)) (depot p) = depot p := by
      have e : (τ ^ b) (depot p) = (τ ^ a) ((τ ^ (b - a)) (depot p)) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
      apply (τ ^ a).injective
      rw [← e, hab]
    have h2 : τ ^ (b - a) = 1 := (hc.pow_eq_one_iff' (hmv _)).2 h1
    have h3 := orderOf_dvd_of_pow_eq_one h2
    rw [hord] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega
  choose k hk hkeq using hex
  have kd : k (depot p) = 0 := hinj _ _ (hk _) (by have := p.hn; omega) (by rw [hkeq]; simp)
  have kne : ∀ i, i ≠ depot p → k i ≠ 0 := by
    intro i hi h0
    apply hi
    rw [← hkeq i, h0]; simp
  have step : ∀ i, τ i ≠ depot p → k (τ i) = k i + 1 := by
    intro i hi
    have e : τ i = (τ ^ (k i + 1)) (depot p) := by
      rw [pow_succ', Equiv.Perm.mul_apply, hkeq]
    rcases lt_or_ge (k i + 1) p.n with hlt | hge
    · apply hinj _ _ (hk _) hlt
      rw [hkeq, ← e]
    · exfalso
      have : k i + 1 = p.n := by have := hk i; omega
      apply hi
      have hpow : τ ^ p.n = 1 := by
        have h0 := pow_orderOf_eq_one τ
        rwa [hord] at h0
      rw [e, this, hpow]; rfl
  refine ⟨⟨fun i j => if j = τ i then 1 else 0, fun i => (k i : ℤ) + 1⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun _ _ => rfl⟩
  · intro i j; dsimp only; split_ifs <;> simp
  · intro i; dsimp only; rw [if_neg (hmv i).symm]
  · intro i; dsimp only; simp
  · intro j
    dsimp only
    rw [Finset.sum_eq_single (τ.symm j)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h; apply hb; rw [h]; simp
    · simp
  · intro i j hi hj hij
    dsimp only
    have hkj := hk j
    have hki := hk i
    have := kne j hj
    by_cases hji : j = τ i
    · rw [if_pos hji]
      have := step i (by rw [← hji]; exact hj)
      rw [hji, this]; push_cast; omega
    · rw [if_neg hji]; omega
  · dsimp only; rw [kd]; simp
  · intro i hi; dsimp only; have := kne i hi; omega
  · intro i _; dsimp only; have := hk i; omega

private lemma mem_inArcs {p : Params} (S : Finset (Fin p.n)) (a : Fin p.n × Fin p.n) :
    a ∈ inArcs S ↔ a.1 ∈ S ∧ a.2 ∈ S ∧ a.1 ≠ a.2 := by
  unfold inArcs
  simp only [Finset.mem_filter, Finset.mem_product]
  tauto

private lemma sum_inArcs {p : Params} (S : Finset (Fin p.n)) (f : Fin p.n → Fin p.n → ℝ) :
    ∑ a ∈ inArcs S, f a.1 a.2 = ∑ i ∈ S, ∑ j ∈ S, (if i = j then 0 else f i j) := by
  unfold inArcs
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : i = j <;> simp [h]

private lemma sec_all (p : Params) (y : Fin p.n → Fin p.n → ℝ)
    (hrow : ∀ i, ∑ j ∈ univ.filter (fun j => j ≠ i), y i j = 1)
    (hcol : ∀ i, ∑ j ∈ univ.filter (fun j => j ≠ i), y j i = 1)
    (hsm : ∀ S : Finset (Fin p.n), 2 ≤ S.card → 2 * S.card ≤ p.n →
       ∑ a ∈ inArcs S, y a.1 a.2 ≤ (S.card : ℝ) - 1)
    (S : Finset (Fin p.n)) (h2 : 2 ≤ S.card) (hn : S.card ≤ p.n - 2) :
    ∑ a ∈ inArcs S, y a.1 a.2 ≤ (S.card : ℝ) - 1 := by
  classical
  by_cases hs : 2 * S.card ≤ p.n
  · exact hsm S h2 hs
  · set z : Fin p.n → Fin p.n → ℝ := fun i j => if i = j then 0 else y i j with hz
    have hrow' : ∀ i, ∑ j, z i j = 1 := by
      intro i
      rw [← hrow i, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h : i = j
      · subst h; simp [hz]
      · simp [hz, h, Ne.symm h]
    have hcol' : ∀ j, ∑ i, z i j = 1 := by
      intro j
      rw [← hcol j, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h : i = j
      · subst h; simp [hz]
      · simp [hz, h]
    have hcard : (Sᶜ).card = p.n - S.card := by
      rw [Finset.card_compl]; simp
    have hT := hsm Sᶜ (by omega) (by omega)
    rw [sum_inArcs] at hT ⊢
    have e1 : ∑ i ∈ S, ∑ j, z i j = S.card := by
      rw [Finset.sum_congr rfl (fun i _ => hrow' i)]; simp
    have e2 : ∑ j ∈ S, ∑ i, z i j = S.card := by
      rw [Finset.sum_congr rfl (fun i _ => hcol' i)]; simp
    have e3 : ∑ i ∈ Sᶜ, ∑ j, z i j = (Sᶜ).card := by
      rw [Finset.sum_congr rfl (fun i _ => hrow' i)]; simp
    have s1 : ∑ i ∈ S, ∑ j, z i j = ∑ i ∈ S, ∑ j ∈ S, z i j + ∑ i ∈ S, ∑ j ∈ Sᶜ, z i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => (Finset.sum_add_sum_compl S (fun j => z i j)).symm)
    have s2 : ∑ j ∈ S, ∑ i, z i j = ∑ j ∈ S, ∑ i ∈ S, z i j + ∑ j ∈ S, ∑ i ∈ Sᶜ, z i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => (Finset.sum_add_sum_compl S (fun j => z j i)).symm)
    have s3 : ∑ i ∈ Sᶜ, ∑ j, z i j = ∑ i ∈ Sᶜ, ∑ j ∈ S, z i j + ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, z i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => (Finset.sum_add_sum_compl S (fun j => z i j)).symm)
    have c1 : ∑ j ∈ S, ∑ i ∈ S, z i j = ∑ i ∈ S, ∑ j ∈ S, z i j := Finset.sum_comm
    have c2 : ∑ j ∈ S, ∑ i ∈ Sᶜ, z i j = ∑ i ∈ Sᶜ, ∑ j ∈ S, z i j := Finset.sum_comm
    have hz' : ∀ (T : Finset (Fin p.n)), ∑ i ∈ T, ∑ j ∈ T, (if i = j then 0 else y i j)
        = ∑ i ∈ T, ∑ j ∈ T, z i j := fun T => rfl
    rw [hz'] at hT ⊢
    linarith

private lemma lp_dot_row {p : Params} (i : Fin p.n) (w : Fin p.n → Fin p.n → ℝ) :
    (Sum.elim (fun i (a : Fin p.n × Fin p.n) => if a.1 = i then (1 : ℝ) else 0)
      (fun j (a : Fin p.n × Fin p.n) => if a.2 = j then (1 : ℝ) else 0) (Sum.inl i)) ⬝ᵥ
      (fun a => w a.1 a.2) = ∑ j, w i j := by
  simp only [Sum.elim_inl, dotProduct, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  simp

private lemma lp_dot_col {p : Params} (j : Fin p.n) (w : Fin p.n → Fin p.n → ℝ) :
    (Sum.elim (fun i (a : Fin p.n × Fin p.n) => if a.1 = i then (1 : ℝ) else 0)
      (fun j (a : Fin p.n × Fin p.n) => if a.2 = j then (1 : ℝ) else 0) (Sum.inr j)) ⬝ᵥ
      (fun a => w a.1 a.2) = ∑ i, w i j := by
  simp only [Sum.elim_inr, dotProduct, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private lemma lp_dot_gm {p : Params} (S : Finset (Fin p.n)) (w : Fin p.n → Fin p.n → ℝ) :
    (fun a : Fin p.n × Fin p.n => if (2 ≤ S.card ∧ 2 * S.card ≤ p.n) ∧ a ∈ inArcs S then (1 : ℝ)
      else 0) ⬝ᵥ (fun a => w a.1 a.2) =
      if 2 ≤ S.card ∧ 2 * S.card ≤ p.n then ∑ a ∈ inArcs S, w a.1 a.2 else 0 := by
  classical
  unfold dotProduct
  by_cases h : 2 ≤ S.card ∧ 2 * S.card ≤ p.n
  · simp only [h, true_and, if_true, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]; congr 1; ext a; simp
  · simp [h]

private lemma sum_erase_ite {p : Params} (S : Finset (Fin p.n)) (i : Fin p.n)
    (f : Fin p.n → ℝ) :
    ∑ j ∈ S.erase i, f j = ∑ j ∈ S, (if i = j then 0 else f j) := by
  classical
  rw [← Finset.filter_ne' S i, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma auxEF_exists (p : Params) : ∃ EF, AuxEF p EF := by
  classical
  have hn := p.hn
  have hcyc : (finRotate p.n).IsCycle := isCycle_finRotate_of_le (by omega)
  have hsupp : (finRotate p.n).support = Finset.univ := support_finRotate_of_le (by omega)
  obtain ⟨v0, hv0, -⟩ := tourOf p (finRotate p.n) hcyc hsupp
  let A : (Fin p.n ⊕ Fin p.n) → (Fin p.n × Fin p.n) → ℝ :=
    Sum.elim (fun i a => if a.1 = i then (1 : ℝ) else 0)
      (fun j a => if a.2 = j then (1 : ℝ) else 0)
  let Gm : Finset (Fin p.n) → (Fin p.n × Fin p.n) → ℝ := fun S a =>
    if (2 ≤ S.card ∧ 2 * S.card ≤ p.n) ∧ a ∈ inArcs S then 1 else 0
  let H : Finset (Fin p.n) → ℝ := fun S =>
    if 2 ≤ S.card ∧ 2 * S.card ≤ p.n then (S.card : ℝ) - 1 else 0
  let hi : Fin p.n × Fin p.n → ℝ := fun a => if a.1 = a.2 then 0 else 1
  have hfe : ∃ y0 : Fin p.n × Fin p.n → ℝ, (∀ k, A k ⬝ᵥ y0 = (fun _ => (1 : ℝ)) k) ∧
      (∀ t, Gm t ⬝ᵥ y0 ≤ H t) ∧ ∀ a, (fun _ => (0 : ℝ)) a ≤ y0 a ∧ y0 a ≤ hi a := by
    refine ⟨fun a => (v0.x a.1 a.2 : ℝ), ?_, ?_, ?_⟩
    · rintro (i | j)
      · have h1 := lp_dot_row (p := p) i (fun i j => (v0.x i j : ℝ))
        have h2 := congrArg (Int.cast : ℤ → ℝ) (hv0.hout i)
        push_cast at h2
        exact h1.trans h2
      · have h1 := lp_dot_col (p := p) j (fun i j => (v0.x i j : ℝ))
        have h2 := congrArg (Int.cast : ℤ → ℝ) (hv0.hin j)
        push_cast at h2
        exact h1.trans h2
    · intro S
      have h1 := lp_dot_gm (p := p) S (fun i j => (v0.x i j : ℝ))
      show (fun a : Fin p.n × Fin p.n => if (2 ≤ S.card ∧ 2 * S.card ≤ p.n) ∧ a ∈ inArcs S
        then (1 : ℝ) else 0) ⬝ᵥ _ ≤ _
      rw [h1]
      by_cases hs : 2 ≤ S.card ∧ 2 * S.card ≤ p.n
      · simp only [hs, and_self, if_true, H]
        have hne : S.Nonempty := Finset.card_pos.1 (by omega)
        have hd := dfj hv0 S hne (by omega)
        have hR : (∑ a ∈ S, ∑ b ∈ S.erase a, (v0.x a b : ℝ)) ≤ (S.card : ℝ) - 1 := by
          exact_mod_cast hd
        rw [sum_inArcs S (fun i j => (v0.x i j : ℝ))]
        simp only [sum_erase_ite] at hR
        exact hR
      · simp [hs, H]
    · intro a
      rcases hv0.hx_bin a.1 a.2 with h | h
      · simp only [h, Int.cast_zero, le_refl, true_and]
        simp only [hi]; split_ifs <;> norm_num
      · simp only [h, Int.cast_one]
        refine ⟨by norm_num, ?_⟩
        have : a.1 ≠ a.2 := fun e => by
          have h0 := hv0.hx_self a.1
          rw [← e] at h
          rw [h0] at h; exact absurd h (by norm_num)
        simp [hi, this]
  obtain ⟨y, hyA, hyG, hyB, α, μ, hμ, hrc⟩ :=
    kkt A (fun _ => (1 : ℝ)) Gm H (fun _ => (0 : ℝ)) hi (fun a => p.c a.1 a.2) hfe
  set y' : Fin p.n → Fin p.n → ℝ := fun i j => y (i, j) with hy'
  have hyd : ∀ i, y' i i = 0 := fun i => by
    have := hyB (i, i)
    simp only [hi, if_true] at this
    exact le_antisymm this.2 this.1
  have hrow : ∀ i, ∑ j ∈ univ.filter (fun j => j ≠ i), y' i j = 1 := by
    intro i
    have h1 : ∑ j, y' i j = 1 := by
      rw [← lp_dot_row (p := p) i y']; exact hyA (Sum.inl i)
    rw [← h1, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : j = i
    · subst h; simp [hyd]
    · simp [h]
  have hcol : ∀ j, ∑ i ∈ univ.filter (fun i => i ≠ j), y' i j = 1 := by
    intro j
    have h1 : ∑ i, y' i j = 1 := by
      rw [← lp_dot_col (p := p) j y']; exact hyA (Sum.inr j)
    rw [← h1, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : i = j
    · subst h; simp [hyd]
    · simp [h]
  have hsm : ∀ S : Finset (Fin p.n), 2 ≤ S.card → 2 * S.card ≤ p.n →
      ∑ a ∈ inArcs S, y' a.1 a.2 ≤ (S.card : ℝ) - 1 := by
    intro S h2 h2n
    have h1 := hyG S
    have h3 := lp_dot_gm (p := p) S y'
    have h4 : Gm S ⬝ᵥ y ≤ H S := h1
    have h5 : (fun a : Fin p.n × Fin p.n => if (2 ≤ S.card ∧ 2 * S.card ≤ p.n) ∧ a ∈ inArcs S
        then (1 : ℝ) else 0) ⬝ᵥ (fun a => y' a.1 a.2) ≤ H S := h4
    rw [h3] at h5
    simpa [H, h2, h2n] using h5
  have hrcE : ∀ (G : Finset (Finset (Fin p.n))) (hG : ∀ S, S ∈ G ↔ (2 ≤ S.card ∧ 2 * S.card ≤ p.n))
      (i j : Fin p.n), i ≠ j →
      auxRC p G (fun i => α (Sum.inl i)) (fun j => α (Sum.inr j))
        (fun S => if 2 ≤ S.card ∧ 2 * S.card ≤ p.n then μ S else 0) i j =
      p.c i j - ∑ k, α k * A k (i, j) - ∑ t, μ t * Gm t (i, j) := by
    intro G hG i j hij
    unfold auxRC
    rw [Fintype.sum_sum_type]
    have e1 : ∑ i', α (Sum.inl i') * A (Sum.inl i') (i, j) = α (Sum.inl i) := by
      simp [A, Finset.sum_ite_eq']
    have e2 : ∑ j', α (Sum.inr j') * A (Sum.inr j') (i, j) = α (Sum.inr j) := by
      simp [A, Finset.sum_ite_eq']
    rw [e1, e2]
    have e3 : ∑ S ∈ G.filter (fun S => i ∈ S ∧ j ∈ S),
        (if 2 ≤ S.card ∧ 2 * S.card ≤ p.n then μ S else 0) = ∑ t, μ t * Gm t (i, j) := by
      have hGeq : G = Finset.univ.filter (fun S : Finset (Fin p.n) =>
          2 ≤ S.card ∧ 2 * S.card ≤ p.n) := by
        ext S; simp [hG]
      rw [hGeq]
      simp only [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      by_cases hs : 2 ≤ S.card ∧ 2 * S.card ≤ p.n
      · by_cases hc : i ∈ S ∧ j ∈ S
        · simp [Gm, mem_inArcs, hs, hc, hij]
        · simp [Gm, mem_inArcs, hs, hc]
          intro h1 h2; exact absurd ⟨h1, h2⟩ hc
      · simp [Gm, hs]
    rw [e3]; ring
  set G : Finset (Finset (Fin p.n)) :=
    Finset.univ.filter (fun S : Finset (Fin p.n) => 2 ≤ S.card ∧ 2 * S.card ≤ p.n) with hGdef
  have hG : ∀ S, S ∈ G ↔ (2 ≤ S.card ∧ 2 * S.card ≤ p.n) := fun S => by simp [hGdef]
  refine ⟨(_, _), G, y', fun i => α (Sum.inl i), fun j => α (Sum.inr j),
    fun S => if 2 ≤ S.card ∧ 2 * S.card ≤ p.n then μ S else 0, finRotate p.n,
    ⟨?_, ?_, hrow, hcol, ?_, ?_, ?_, ?_, ?_⟩, hcyc, hsupp, rfl, rfl⟩
  · intro S hS
    have := (hG S).1 hS
    omega
  · intro i j hij
    have := hyB (i, j)
    simp only [hi, hij, if_false] at this
    exact this
  · intro S hS
    have := (hG S).1 hS
    exact hsm S this.1 this.2
  · intro S h2 hn2
    exact sec_all p y' hrow hcol hsm S h2 hn2
  · intro S hS
    have hs := (hG S).1 hS
    simp only [hs, and_self, if_true]
    have := hμ S
    refine ⟨this.1, fun hne => ?_⟩
    have h1 := this.2 hne
    have h3 := lp_dot_gm (p := p) S y'
    have h5 : (fun a : Fin p.n × Fin p.n => if (2 ≤ S.card ∧ 2 * S.card ≤ p.n) ∧ a ∈ inArcs S
        then (1 : ℝ) else 0) ⬝ᵥ (fun a => y' a.1 a.2) = H S := h1
    rw [h3] at h5
    simpa [H, hs] using h5
  · intro S hS
    have : ¬ (2 ≤ S.card ∧ 2 * S.card ≤ p.n) := fun h => hS ((hG S).2 h)
    simp [this]
  · intro i j hij
    rw [hrcE G hG i j hij]
    obtain ⟨h1, h2, h3⟩ := hrc (i, j) (by simp [hi, hij])
    refine ⟨fun h => h1 h, fun h => h2 (by simpa [hi, hij] using h), fun ha hb => h3 ha ?_⟩
    simpa [hi, hij] using hb

private lemma dfj_real {p : Params} {v : Vars p} (hv : Feasible p v) (S : Finset (Fin p.n))
    (h2 : 2 ≤ S.card) (hlt : S.card < p.n) :
    ∑ a ∈ inArcs S, (v.x a.1 a.2 : ℝ) ≤ (S.card : ℝ) - 1 := by
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hd := dfj hv S hne hlt
  have hR : (∑ a ∈ S, ∑ b ∈ S.erase a, (v.x a b : ℝ)) ≤ (S.card : ℝ) - 1 := by
    exact_mod_cast hd
  rw [sum_inArcs S (fun i j => (v.x i j : ℝ))]
  simp only [sum_erase_ite] at hR
  exact hR

private lemma x_row {p : Params} {v : Vars p} (hv : Feasible p v) (i : Fin p.n) :
    ∑ j ∈ univ.filter (fun j => j ≠ i), (v.x i j : ℝ) = 1 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (hv.hout i)
  push_cast at h
  rw [← h, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j = i
  · subst hj; simp [hv.hx_self]
  · simp [hj]

private lemma x_col {p : Params} {v : Vars p} (hv : Feasible p v) (j : Fin p.n) :
    ∑ i ∈ univ.filter (fun i => i ≠ j), (v.x i j : ℝ) = 1 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (hv.hin j)
  push_cast at h
  rw [← h, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hj : i = j
  · subst hj; simp [hv.hx_self]
  · simp [hj]

private lemma row_ite {p : Params} (Z : Fin p.n → Fin p.n → ℝ)
    (hrow : ∀ i, ∑ j ∈ univ.filter (fun j => j ≠ i), Z i j = 1) (i : Fin p.n) :
    ∑ j, (if i = j then 0 else Z i j) = 1 := by
  rw [← hrow i, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma col_ite {p : Params} (Z : Fin p.n → Fin p.n → ℝ)
    (hcol : ∀ j, ∑ i ∈ univ.filter (fun i => i ≠ j), Z i j = 1) (j : Fin p.n) :
    ∑ i, (if i = j then 0 else Z i j) = 1 := by
  rw [← hcol j, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma obj_eq (p : Params) (v : Vars p) (hv : Feasible p v) :
    obj p v = ∑ a ∈ inArcs (univ : Finset (Fin p.n)), p.c a.1 a.2 * (v.x a.1 a.2 : ℝ) := by
  rw [sum_inArcs (univ : Finset (Fin p.n)) (fun i j => p.c i j * (v.x i j : ℝ))]
  unfold obj
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : i = j
  · subst h; simp [hv.hx_self]
  · simp [h]

private lemma dual_identity (p : Params) (G : Finset (Finset (Fin p.n))) (π σ : Fin p.n → ℝ)
    (μ : Finset (Fin p.n) → ℝ) (Z : Fin p.n → Fin p.n → ℝ)
    (hrow : ∀ i, ∑ j ∈ univ.filter (fun j => j ≠ i), Z i j = 1)
    (hcol : ∀ j, ∑ i ∈ univ.filter (fun i => i ≠ j), Z i j = 1) :
    ∑ a ∈ inArcs (univ : Finset (Fin p.n)), p.c a.1 a.2 * Z a.1 a.2 =
      ∑ a ∈ inArcs (univ : Finset (Fin p.n)), auxRC p G π σ μ a.1 a.2 * Z a.1 a.2
      + ∑ i, π i + ∑ j, σ j + ∑ S ∈ G, μ S * ∑ a ∈ inArcs S, Z a.1 a.2 := by
  classical
  have hc : ∀ a ∈ inArcs (univ : Finset (Fin p.n)), p.c a.1 a.2 * Z a.1 a.2 =
      auxRC p G π σ μ a.1 a.2 * Z a.1 a.2 + π a.1 * Z a.1 a.2 + σ a.2 * Z a.1 a.2 +
        (∑ S ∈ G.filter (fun S => a.1 ∈ S ∧ a.2 ∈ S), μ S) * Z a.1 a.2 := by
    intro a _
    unfold auxRC; ring
  rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have hπ : ∑ a ∈ inArcs (univ : Finset (Fin p.n)), π a.1 * Z a.1 a.2 = ∑ i, π i := by
    rw [sum_inArcs (univ : Finset (Fin p.n)) (fun i j => π i * Z i j)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 := row_ite Z hrow i
    calc ∑ j, (if i = j then 0 else π i * Z i j) = π i * ∑ j, (if i = j then 0 else Z i j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          split_ifs <;> simp
      _ = π i := by rw [h1, mul_one]
  have hσ : ∑ a ∈ inArcs (univ : Finset (Fin p.n)), σ a.2 * Z a.1 a.2 = ∑ j, σ j := by
    rw [sum_inArcs (univ : Finset (Fin p.n)) (fun i j => σ j * Z i j), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h1 := col_ite Z hcol j
    calc ∑ i, (if i = j then 0 else σ j * Z i j) = σ j * ∑ i, (if i = j then 0 else Z i j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          split_ifs <;> simp
      _ = σ j := by rw [h1, mul_one]
  have hμ : ∑ a ∈ inArcs (univ : Finset (Fin p.n)),
      (∑ S ∈ G.filter (fun S => a.1 ∈ S ∧ a.2 ∈ S), μ S) * Z a.1 a.2 =
      ∑ S ∈ G, μ S * ∑ a ∈ inArcs S, Z a.1 a.2 := by
    calc ∑ a ∈ inArcs (univ : Finset (Fin p.n)),
          (∑ S ∈ G.filter (fun S => a.1 ∈ S ∧ a.2 ∈ S), μ S) * Z a.1 a.2
        = ∑ a ∈ inArcs (univ : Finset (Fin p.n)),
            ∑ S ∈ G, (if a ∈ inArcs S then μ S * Z a.1 a.2 else 0) := by
          refine Finset.sum_congr rfl (fun a ha => ?_)
          have hne : a.1 ≠ a.2 := ((mem_inArcs _ a).1 ha).2.2
          rw [Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          by_cases hS : a.1 ∈ S ∧ a.2 ∈ S
          · have : a ∈ inArcs S := (mem_inArcs _ a).2 ⟨hS.1, hS.2, hne⟩
            simp [hS, this]
          · have : a ∉ inArcs S := fun h => hS ⟨((mem_inArcs _ a).1 h).1, ((mem_inArcs _ a).1 h).2.1⟩
            simp [hS, this]
      _ = ∑ S ∈ G, ∑ a ∈ inArcs (univ : Finset (Fin p.n)),
            (if a ∈ inArcs S then μ S * Z a.1 a.2 else 0) := Finset.sum_comm
      _ = ∑ S ∈ G, μ S * ∑ a ∈ inArcs S, Z a.1 a.2 := by
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [← Finset.sum_filter, Finset.mul_sum]
          have : (inArcs (univ : Finset (Fin p.n))).filter (fun a => a ∈ inArcs S) = inArcs S := by
            ext a
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            intro h
            have := (mem_inArcs _ a).1 h
            exact (mem_inArcs _ a).2 ⟨Finset.mem_univ _, Finset.mem_univ _, this.2.2⟩
          rw [this]
  rw [hπ, hσ, hμ]

private lemma weak_duality (p : Params) (G : Finset (Finset (Fin p.n))) (y : Fin p.n → Fin p.n → ℝ)
    (π σ : Fin p.n → ℝ) (μ : Finset (Fin p.n) → ℝ) (hs : AuxSpec p G y π σ μ)
    (v : Vars p) (hv : Feasible p v) :
    (0 ≤ obj p v - ∑ a ∈ inArcs (univ : Finset (Fin p.n)), p.c a.1 a.2 * y a.1 a.2) ∧
    ∀ b : Fin p.n × Fin p.n, b.1 ≠ b.2 →
      auxRC p G π σ μ b.1 b.2 * ((v.x b.1 b.2 : ℝ) - y b.1 b.2) ≤
        obj p v - ∑ a ∈ inArcs (univ : Finset (Fin p.n)), p.c a.1 a.2 * y a.1 a.2 := by
  obtain ⟨hG1, hbox, hrowy, hcoly, hsecG, -, hμ, hμ0, hrc⟩ := hs
  have hn := p.hn
  have hX := dual_identity p G π σ μ (fun i j => (v.x i j : ℝ)) (x_row hv) (x_col hv)
  have hY := dual_identity p G π σ μ y hrowy hcoly
  rw [obj_eq p v hv, hX]
  rw [hY]
  have hT : ∀ a ∈ inArcs (univ : Finset (Fin p.n)),
      0 ≤ auxRC p G π σ μ a.1 a.2 * ((v.x a.1 a.2 : ℝ) - y a.1 a.2) := by
    intro a ha
    have hne : a.1 ≠ a.2 := ((mem_inArcs _ a).1 ha).2.2
    obtain ⟨hr0, hr1, hr2⟩ := hrc a.1 a.2 hne
    obtain ⟨hb0, hb1⟩ := hbox a.1 a.2 hne
    have hx01 : (v.x a.1 a.2 : ℝ) = 0 ∨ (v.x a.1 a.2 : ℝ) = 1 := by
      rcases hv.hx_bin a.1 a.2 with h | h <;> simp [h]
    by_cases h0 : y a.1 a.2 = 0
    · have := hr0 h0
      rw [h0]
      rcases hx01 with h | h <;> rw [h] <;> nlinarith
    · by_cases h1 : y a.1 a.2 = 1
      · have := hr1 h1
        rw [h1]
        rcases hx01 with h | h <;> rw [h] <;> nlinarith
      · have := hr2 (lt_of_le_of_ne hb0 (Ne.symm h0)) (lt_of_le_of_ne hb1 h1)
        rw [this]; simp
  have hU : ∀ S ∈ G, 0 ≤ μ S * (∑ a ∈ inArcs S, (v.x a.1 a.2 : ℝ) - ∑ a ∈ inArcs S, y a.1 a.2) := by
    intro S hS
    obtain ⟨hm1, hm2⟩ := hμ S hS
    obtain ⟨hc1, hc2, hc3⟩ := hG1 S hS
    have hX' := dfj_real hv S hc1 (by omega)
    by_cases hz : μ S = 0
    · simp [hz]
    · have := hm2 hz
      apply mul_nonneg_of_nonpos_of_nonpos hm1
      linarith
  have hsplit : ∑ S ∈ G, μ S * ∑ a ∈ inArcs S, (v.x a.1 a.2 : ℝ) -
      ∑ S ∈ G, μ S * ∑ a ∈ inArcs S, y a.1 a.2 =
      ∑ S ∈ G, μ S * (∑ a ∈ inArcs S, (v.x a.1 a.2 : ℝ) - ∑ a ∈ inArcs S, y a.1 a.2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun S _ => by ring)
  have hsplit2 : ∑ a ∈ inArcs (univ : Finset (Fin p.n)),
        auxRC p G π σ μ a.1 a.2 * (v.x a.1 a.2 : ℝ) -
      ∑ a ∈ inArcs (univ : Finset (Fin p.n)), auxRC p G π σ μ a.1 a.2 * y a.1 a.2 =
      ∑ a ∈ inArcs (univ : Finset (Fin p.n)),
        auxRC p G π σ μ a.1 a.2 * ((v.x a.1 a.2 : ℝ) - y a.1 a.2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun S _ => by ring)
  have hUs : 0 ≤ ∑ S ∈ G, μ S * (∑ a ∈ inArcs S, (v.x a.1 a.2 : ℝ) -
      ∑ a ∈ inArcs S, y a.1 a.2) := Finset.sum_nonneg hU
  have hTs : 0 ≤ ∑ a ∈ inArcs (univ : Finset (Fin p.n)),
        auxRC p G π σ μ a.1 a.2 * ((v.x a.1 a.2 : ℝ) - y a.1 a.2) := Finset.sum_nonneg hT
  refine ⟨by linarith, fun b hb => ?_⟩
  have hbm : b ∈ inArcs (univ : Finset (Fin p.n)) :=
    (mem_inArcs _ b).2 ⟨Finset.mem_univ _, Finset.mem_univ _, hb⟩
  have := Finset.single_le_sum hT hbm
  linarith

private lemma exists_min (p : Params) (x : Vars p) (hx : Feasible p x) :
    ∃ x' : Vars p, Feasible p x' ∧ ∀ z : Vars p, Feasible p z → obj p x' ≤ obj p z := by
  have hfin : {v : Vars p | Feasible p v}.Finite := by
    let F : Vars p → (Fin p.n → Fin p.n → ℤ) × (Fin p.n → ℤ) := fun v => (v.x, v.u)
    have hinj : Set.InjOn F {v | Feasible p v} := by
      intro a _ b _ h
      cases a; cases b
      simp only [F, Prod.mk.injEq] at h
      rw [h.1, h.2]
    apply Set.Finite.of_finite_image _ hinj
    refine Set.Finite.subset (s := (Set.univ.pi fun _ : Fin p.n =>
      Set.univ.pi fun _ : Fin p.n => Set.Icc (0 : ℤ) 1) ×ˢ
        (Set.univ.pi fun _ : Fin p.n => Set.Icc (1 : ℤ) p.n)) ?_ ?_
    · exact (Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).prod
        (Set.Finite.pi fun _ => Set.finite_Icc _ _)
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨fun i _ j _ => ?_, fun i _ => ?_⟩
      · rcases hv.hx_bin i j with h | h <;> simp [F, h]
      · by_cases hi : i = depot p
        · subst hi; have := p.hn; simp [F, hv.hu_depot]; omega
        · have := hv.hu_lo i hi
          have := hv.hu_hi i hi
          simp only [F, Set.mem_Icc]; omega
  obtain ⟨x', hx'mem, hx'min⟩ := Set.exists_min_image _ (obj p) hfin ⟨x, hx⟩
  exact ⟨x', hx'mem, fun z hz => hx'min z hz⟩

theorem cut_safe : formulation.SafeCut Cut := by
  intro p x hx
  have hx : Feasible p x := hx
  have hn := p.hn
  have hspecEF : AuxEF p (auxEF p) := Classical.epsilon_spec (auxEF_exists p)
  obtain ⟨G, y, π, σ, μ, τ, hspec, hcyc, hsupp, hE, hF⟩ := hspecEF
  obtain ⟨vτ, hvτ, hvτx⟩ := tourOf p τ hcyc hsupp
  obtain ⟨x', hx', hmin⟩ := exists_min p x hx
  refine ⟨x', hx', ?_, hmin x hx⟩
  refine ⟨?_, fun h5 => ⟨?_, ?_⟩⟩
  · intro i hi
    have h1 := after_depot hx' i hi
    have h2 := before_depot hx' i hi
    have h3 := hx'.hx_bin (depot p) i
    have h4 := hx'.hx_bin i (depot p)
    have h5' := hx'.hu_lo i hi
    have h6 := hx'.hu_hi i hi
    rcases h3 with a | a <;> rcases h4 with b | b <;> rw [a, b] <;> constructor <;> omega
  · rw [hE]
    apply Finset.sum_eq_zero
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨-, hane, hlt⟩ := ha
    obtain ⟨hw0, hw⟩ := weak_duality p G y π σ μ hspec x' hx'
    obtain ⟨hv0, -⟩ := weak_duality p G y π σ μ hspec vτ hvτ
    have hobjτ : obj p vτ = ∑ k : Fin p.n, p.c k (τ k) := by
      unfold obj
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [hvτx]
    have hmin' := hmin vτ hvτ
    have htol : 0 < 1e-5 * |∑ k : Fin p.n, p.c k (τ k)| + 1e-6 := by positivity
    by_contra hne
    have hx1 : x'.x a.1 a.2 = 1 := (hx'.hx_bin a.1 a.2).resolve_left hne
    obtain ⟨hb0, hb1⟩ := hspec.2.1 a.1 a.2 hane
    obtain ⟨hr0, hr1, hr2⟩ := hspec.2.2.2.2.2.2.2.2 a.1 a.2 hane
    have hpos : 0 < auxRC p G π σ μ a.1 a.2 := by
      have := hv0
      rw [hobjτ] at this
      linarith
    have hy0 : y a.1 a.2 = 0 := by
      by_contra hy
      by_cases h1 : y a.1 a.2 = 1
      · have := hr1 h1; linarith
      · have := hr2 (lt_of_le_of_ne hb0 (Ne.symm hy)) (lt_of_le_of_ne hb1 h1)
        linarith
    have := hw a hane
    rw [hx1, hy0] at this
    rw [hobjτ] at hmin'
    simp at this
    linarith
  · intro S hS hlt
    rw [hF] at hS
    obtain ⟨hSG, -⟩ := Finset.mem_filter.1 hS
    obtain ⟨h1, h2, h3⟩ := hspec.1 S hSG
    have hR := dfj_real hx' S h1 (by omega)
    have hsub : ∑ a ∈ arcsIn S (auxEF p).1, (x'.x a.1 a.2 : ℝ) ≤
        ∑ a ∈ inArcs S, (x'.x a.1 a.2 : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro a _ _
        rcases hx'.hx_bin a.1 a.2 with h | h <;> simp [h]
    have : (∑ a ∈ arcsIn S (auxEF p).1, (x'.x a.1 a.2 : ℝ)) ≤ (S.card : ℝ) - 1 :=
      hsub.trans hR
    exact_mod_cast this
