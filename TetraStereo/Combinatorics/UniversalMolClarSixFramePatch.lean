import TetraStereo.Combinatorics.UniversalMolClarSixFrameMatching

/-! # The 50-site patch has a fixed product supplement strictly shorter than every shifted-line one
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Matching Support Patch50

theorem odd_patch (d : ℕ) : 679 ≠ 2^d := by
  cases d
  · decide
  rw [pow_succ]
  omega

theorem patch_short : Adequate G.edge 1356 :=
  matching_short (m := 679) chart drawings (by decide) odd_patch

theorem patch_range : 1190 ≤ Curve.minimum ∧ Curve.minimum ≤ 1356 :=
  ⟨Curve.patch_range.1,Curve.optimal.2 patch_short⟩

theorem patch_gap {R : Sites Idx → Dial} (w : Bethe.Fits R (spanMap G.edge) 680)
    {S : Finset ℝ} (s : Bethe.Sufficient G.edge R S) :
    Curve.minimum < S.card := by
  have t : 1357 ≤ S.card := (Bethe.matching_iff (a := 678) chart w S).mp s
  exact lt_of_le_of_lt patch_range.2 (by omega)

/-- Only the strengthened lower endpoint depends on the external
nonimmersion consequence. -/
theorem patch_conditional (h : ¬Menu.Nonsingular 680 680 1341) :
    1341 ≤ Curve.minimum ∧ Curve.minimum ≤ 1356 :=
  ⟨(Curve.patch_conditional h).1,patch_range.2⟩

assert_kernel_only patch_short
assert_kernel_only patch_range
assert_kernel_only patch_gap
assert_kernel_only patch_conditional
end
end TetraStereo.Clar.Six.Frame
