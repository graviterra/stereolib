import TetraStereo.Combinatorics.UniversalMolValenceMatch

/-! # The same local demands, with and without a global assignment -/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence
open OneCenter HexagonStrip
open MolQuery (Cert expanded PointMap Rows)

namespace Lewis

def inspect (src : String) (r : Profile := #[]) : Option (Bool × ℕ) :=
  match parseAndNormalizeOpenSMILESCertified src with
  | .error _ => none
  | .ok c =>
    let m := expanded c
    some ((List.finRange m.atomCount).all (localOK r m), (choices r m).length)

def placements (src : String) : List (List (ℕ × ℕ)) :=
  match parseAndNormalizeOpenSMILESCertified src with
  | .error _ => []
  | .ok c => (choices #[] (expanded c)).map fun ds => ds.map RawBond.edgeKey

#guard inspect "c1ccccc1" == some (true,2)
#guard inspect "c1cccc1" == some (true,0)
#guard inspect "n1ccccc1" == some (true,2)
#guard inspect "[nH]1cccc1" == some (true,1)
#guard inspect "c1ccc2ccccc2c1" == some (true,3)
#guard inspect "C1=CC=CC=C1" == some (true,1)
#guard inspect "c1ccc1" == some (true,2)
#guard inspect "C1=N/CCCCCC/1" == some (true,1)
#guard inspect "C1=N/CCCCCC\\1" == some (true,1)
#guard inspect "F/N=N/F" == some (true,1)
#guard inspect "C[S@](=O)C" == some (false,0)
#guard inspect "C[S@](=O)C" #[none,some {slots := 5}] == some (true,1)

set_option maxHeartbeats 3500000 in
theorem pentagon : inspect "c1cccc1" = some (true,0) := by decide +kernel

set_option maxHeartbeats 3500000 in
theorem benzene : inspect "c1ccccc1" = some (true,2) := by decide +kernel

assert_kernel_only pentagon
assert_kernel_only benzene
end Lewis
end TetraStereo.Combinatorics.UniversalStereo.Valence
