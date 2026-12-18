import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuPower

/-! # At least 1023 scalar readings or 1190 rank-one probabilities on the fifty-site patch
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

open Matching Support Patch50
variable {S T : Type*} [Fintype S] [Fintype T]

theorem patch_obstruction (A : S → Bits Idx → ℂ) (L : T → Reading (Bits Idx))
    (h : Fintype.card S + Fintype.card T < 1023 + min (Fintype.card S) 167) :
    ∃ f g : Bits Idx → ℂ, Drawn G.edge (vector f) ∧ Drawn G.edge (vector g) ∧
      Rivals f g ∧ SameZ (vector f) (vector g) ∧ Six.Products (vector f) (vector g) ∧
      (∀ j, score (A j) f = score (A j) g) ∧
      (∀ j, L j (gram (vector f)) = L j (gram (vector g))) := by
  apply fixed_list chart A L _ _ Fan.row_1023
  · rw [drawings]; exact h
  · rw [drawings]; decide
  rw [drawings]

theorem patch_mixed_lower {A : S → Bits Idx → ℂ} {L : T → Reading (Bits Idx)}
    (h : separates G.edge (Sum.elim (fun i => readout (A i)) L)) :
    1023 + min (Fintype.card S) 167 ≤ Fintype.card S + Fintype.card T := by
  have t := power_mixed (d := 9) chart (by rw [drawings]; decide) (by rw [drawings]; decide) h
  rw [drawings] at t
  exact t

theorem patch_linear_lower {L : T → Reading (Bits Idx)} (h : separates G.edge L) :
    1023 ≤ Fintype.card T :=
  power_linear (d := 9) chart (by rw [drawings]; decide) (by rw [drawings]; decide) h

theorem patch_rank_lower {A : T → Bits Idx → ℂ}
    (h : separates G.edge (fun i => readout (A i))) :
    1190 ≤ Fintype.card T := by
  have t := power_rank (d := 9) chart (by rw [drawings]; decide) (by rw [drawings]; decide) h
  rw [drawings] at t
  exact t

theorem patch_product_lower {W : T → Product.Row (Sites Idx)}
    (h : separates G.edge (fun i => Six.probe (Product.effect (W i)))) :
    1190 ≤ Fintype.card T := patch_rank_lower (A := fun i => flattened (W i)) h

assert_kernel_only patch_obstruction
assert_kernel_only patch_mixed_lower
assert_kernel_only patch_linear_lower
assert_kernel_only patch_rank_lower
assert_kernel_only patch_product_lower
end
end TetraStereo.Clar.Six.Menu
