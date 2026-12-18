import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuNecessary

/-! # An explicit interface to external nonimmersion results
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

open Matching Support Patch50
variable {T : Type*} [Fintype T]

/-- This unconditional reduction states exactly what a shorter list would imply. -/
theorem short_forces_map {L : T → Reading (Bits Idx)} (h : separates G.edge L)
    (m : Fintype.card T ≤ 1340) : Nonsingular 680 680 1341 :=
  necessary chart h (by rw [drawings]) (by rw [drawings]) (Nat.succ_le_succ m)

/-- The antecedent uses the real projective nonimmersion theorem of
Davis and Mahowald (1978), via the classical immersion criterion for
nonsingular bilinear maps. These external results are not formalized here. -/
theorem conditional_1341 (ext : ¬Nonsingular 680 680 1341)
    {L : T → Reading (Bits Idx)} (h : separates G.edge L) : 1341 ≤ Fintype.card T := by
  by_contra! n
  exact ext (short_forces_map h (Nat.le_of_lt_succ n))

assert_kernel_only short_forces_map
assert_kernel_only conditional_1341
end
end TetraStereo.Clar.Six.Menu
