import Rule1bStagedTree

namespace Rule1bStagedReport
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open TetraStereo.Examples.BlueBookRingDuplicate (molecule isotopeControl)
open Rule1bStagedTree (view)
open private orderAt? expectedOrder vertices from Rule1bFocusRegions
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

elab "alcoholAddresses%" : term => do
  return Lean.toExpr (vertices molecule view)

def addresses : List (List Nat) := alcoholAddresses%

theorem addresses_checked : vertices molecule view = addresses := by decide +kernel

private theorem cons_checked {α : Type} {p : α → Bool} {x : α} {xs : List α}
    (head : p x = true) (tail : xs.all p = true) : (x :: xs).all p = true := by
  simp [head,tail]

private def correct (m : RawMolecule) (f : List Nat) :=
  orderAt? m view f == some (expectedOrder f)

private theorem source_rows : addresses.all (correct molecule) = true := by
  unfold addresses
  repeat' (apply cons_checked; · decide +kernel)
  rfl

private theorem finish (m : RawMolecule) (paths : vertices m view = addresses)
    (rows : addresses.all (correct m) = true) : Rule1bFocusRegions.verifies m view = true := by
  unfold Rule1bFocusRegions.verifies
  rw [paths]
  apply Bool.and_eq_true_iff.mpr
  exact ⟨rows,by decide +kernel⟩

theorem verified : Rule1bFocusRegions.verifies molecule view = true :=
  finish molecule addresses_checked source_rows

end Rule1bStagedReport
assert_kernel_only Rule1bStagedReport.verified
