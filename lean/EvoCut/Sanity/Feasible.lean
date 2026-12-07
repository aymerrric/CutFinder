import EvoCut.Problems.Mcnd
import EvoCut.Problems.Gisp
import EvoCut.Problems.Corridor
import EvoCut.Problems.Imo6

/-!
# The models written on 30 Nov 2026 are not vacuous

If a model's `Feasible` could never hold, every cut would be "valid" for it. Each example below
builds a small instance and an explicit point, and proves the point feasible: the assumptions
and the constraints can hold together. Built with the library (`lake build`), so a change that
makes a model empty breaks the build.
-/

open BigOperators Finset

namespace EvoCut.Sanity

/-- GISP: two nodes joined by a permanent edge, one chosen. -/
def gisp : Gisp.Params where
  n := 2; nP := 1; nR := 0
  pu := fun _ => 0; pv := fun _ => 1; ru := Fin.elim0; rv := Fin.elim0
  weight := 1; cost := 1
  hP_lt := fun _ => by decide
  hR_lt := fun e => e.elim0
  hR_inj := fun e => e.elim0
  hweight_nn := by norm_num
  hcost_nn := by norm_num

example : Gisp.Feasible gisp ⟨![1, 0], Fin.elim0⟩ where
  hx_bin := by intro i; fin_cases i <;> simp
  hy_bin := fun e => e.elim0
  hperm := by intro e; fin_cases e; simp [gisp]
  hrem := fun e => e.elim0

/-- MCND: one arc from node 0 to node 1, one commodity of demand 1 along it. -/
def mcnd : Mcnd.Params where
  nN := 2; nA := 1; nK := 1
  tail := fun _ => 0; head := fun _ => 1
  c := fun _ => 1; f := fun _ => 1; u := fun _ => 1; d := fun _ => 1
  O := fun _ => 0; D := fun _ => 1
  hc_nn := fun _ => by norm_num
  hf_nn := fun _ => by norm_num
  hu_nn := fun _ => by norm_num
  hd_pos := fun _ => by norm_num
  hOD := fun _ => by decide
  hloop := fun _ => by decide
  harc_inj := fun a b _ _ => Subsingleton.elim a b

example : Mcnd.Feasible mcnd ⟨fun _ _ => 1, fun _ => 1⟩ where
  hx_nn := fun _ _ => by norm_num
  hy_bin := fun _ => Or.inr rfl
  hflow := by
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp [Mcnd.outflow, Mcnd.inflow, Mcnd.supply, mcnd]
  hcap := fun _ => by simp [mcnd]

/-- Corridor: two neighbouring cells, both reserves; one unit flows from the first to the second. -/
def corridor : Corridor.Params where
  n := 2; m := 1; eu := fun _ => 0; ev := fun _ => 1; nR := 2; reserve := id
  cost := fun _ => 1; utility := fun _ => 1; budget := 2
  hn2 := le_refl 2
  hnR := by norm_num
  hR2 := ⟨0, 1, by decide⟩
  hloop := fun _ => by decide
  hedge_inj := fun e e' _ => Subsingleton.elim e e'
  hcost_nn := fun _ => by norm_num
  hutility_nn := fun _ => by norm_num

example : Corridor.Feasible corridor ⟨fun _ => 1, fun a => if a.2 then 0 else 1, 2⟩ where
  hx_bin := fun _ => Or.inr rfl
  hf_nn := by intro a; dsimp only; split_ifs <;> norm_num
  hy_nn := by norm_num
  hbudget := by
    change ∑ _i : Fin 2, (1 : ℝ) * ((1 : ℤ) : ℝ) ≤ 2
    norm_num
  hreserve := fun _ => rfl
  hsource := by
    change (2 : ℝ) = ∑ _i : Fin 2, ((1 : ℤ) : ℝ)
    norm_num
  harc := by
    intro a
    change (if a.2 then (0 : ℝ) else 1) ≤ ((2 : ℕ) : ℝ) * ((1 : ℤ) : ℝ)
    split_ifs <;> norm_num
  hbalance := by
    intro j
    change Fin 2 at j
    change (∑ a ∈ univ.filter (fun a : Fin 1 × Bool => (if a.2 then (0 : Fin 2) else 1) = j), (if a.2 then (0 : ℝ) else 1))
        + (if j = (0 : Fin 2) then (2 : ℝ) else 0) = ((1 : ℤ) : ℝ)
        + ∑ a ∈ univ.filter (fun a : Fin 1 × Bool => (if a.2 then (1 : Fin 2) else 0) = j), (if a.2 then (0 : ℝ) else 1)
    simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton]
    fin_cases j <;> norm_num

/-- IMO6, N = 2: holes on the diagonal, two 1 x 1 tiles (the strip of column 2 on row 1, the
strip of column 1 on row 2). Two tiles is the minimum (N + 2√N - 3 ≈ 1.83). -/
def imo6 : Imo6.Params := ⟨2, by norm_num, le_refl 2⟩

/-- 1 on the cell (strip a..b, row i) of a tile, written as the list of its three indices. -/
def tile (a b i : Fin 2) : ℤ := if (a, b, i) = (1, 1, 0) ∨ (a, b, i) = (0, 0, 1) then 1 else 0

example : Imo6.Feasible imo6 ⟨fun i j => if i = j then 1 else 0, tile, tile, tile⟩ where
  hh_bin := by intro i j; by_cases h : i = j <;> simp [h]
  hx_bin := by intro a b i _; show tile a b i = 0 ∨ tile a b i = 1; unfold tile; split_ifs <;> simp
  hs_bin := by intro a b i _; show tile a b i = 0 ∨ tile a b i = 1; unfold tile; split_ifs <;> simp
  ht_bin := by intro a b i _; show tile a b i = 0 ∨ tile a b i = 1; unfold tile; split_ifs <;> simp
  hrow := by intro i; fin_cases i <;> simp [imo6]
  hcol := by intro j; fin_cases j <;> simp [imo6]
  hcover := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  htop := by intro a b _; simp
  hmid := by
    intro a b i hi _
    fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all [tile]
  hbottom := by intro a b _; simp

end EvoCut.Sanity
