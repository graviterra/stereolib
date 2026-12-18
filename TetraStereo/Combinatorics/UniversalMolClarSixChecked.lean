import TetraStereo.Combinatorics.UniversalMolClarSixTable

/-! # Kernel verification of the 39 paired columns and the integer inverse -/
namespace TetraStereo.Clar.Patch50
open Six Packed
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

theorem two_holes : zeros bothX = 2 := by decide +kernel

theorem pairs_ok : ∀ j, verifyPair G bothX spectators (witnesses j) = true := by
  decide +kernel

theorem inverse_ok : ∀ j, verifyInverse witnesses (inverseColumns j) j = true := by
  decide +kernel

theorem free_moments :
    Free (jointRows (k := 90047) G bothX spectators (outcome chartRows)) :=
  full_rows stair two_holes pairs_ok inverse_ok

assert_kernel_only free_moments
end
end TetraStereo.Clar.Patch50
