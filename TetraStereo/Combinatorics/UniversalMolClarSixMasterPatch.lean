import TetraStereo.Combinatorics.UniversalMolClarSixMasterProduct

/-! # Two fewer fixed probabilities on the 50-site patch
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Quantum Inertia Matching Support Patch50

theorem patch_short : Adequate G.edge 1355 :=
  matching (d := 680) (by decide) chart drawings

theorem patch_range : 1190 ≤ Curve.minimum ∧ Curve.minimum ≤ 1355 :=
  ⟨Curve.patch_range.1,Curve.optimal.2 patch_short⟩

theorem patch_gap {R : Sites Idx → Dial} (w : Bethe.Fits R (spanMap G.edge) 680)
    {S : Finset ℝ} (s : Bethe.Sufficient G.edge R S) :
    Curve.minimum + 2 ≤ S.card := by
  have t : 1357 ≤ S.card := (Bethe.matching_iff (a := 678) chart w S).mp s
  exact le_trans (Nat.add_le_add_right patch_range.2 2) t

/-- The stronger lower endpoint uses the stated nonimmersion consequence. -/
theorem patch_conditional (h : ¬Menu.Nonsingular 680 680 1341) :
    1341 ≤ Curve.minimum ∧ Curve.minimum ≤ 1355 :=
  ⟨(Curve.patch_conditional h).1,patch_range.2⟩

assert_kernel_only patch_short
assert_kernel_only patch_range
assert_kernel_only patch_gap
assert_kernel_only patch_conditional
end
end TetraStereo.Clar.Six.Master
