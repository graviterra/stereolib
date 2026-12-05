import Rule1bLigandConflict
import TetraStereo.Engine.RingRecordAdmission

/-! Kernel-checked materialization of the fixed Blue Book alcohol digraph. -/
namespace Rule1bStagedTree
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open TetraStereo.Examples.BlueBookRingDuplicate (molecule isotopeControl)
open private coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

/-- The elaborator proposes a literal. Its equality to the raw occurrence
generator is established separately in the kernel. -/
elab "alcoholTree%" : term => do
  let some tree := coreTree? molecule 1 [] | throwError "missing C-1 occurrence tree"
  match Lean.Parser.runParserCategory (← Lean.getEnv) `term (reprStr tree) with
  | .error msg => throwError "{msg}"
  | .ok stx => Lean.Elab.Term.elabTerm stx none

def view : CanonicalSourceTree := alcoholTree%

theorem occurrences : RingCoreCopies.occurrenceTree? molecule (molecule.atomCount+2)
    (canonicalCenterRoot 1) = some view := by decide +kernel

theorem isotope_occurrences : RingCoreCopies.occurrenceTree? isotopeControl (isotopeControl.atomCount+2)
    (canonicalCenterRoot 1) = some view := by decide +kernel

private theorem at_root (m : RawMolecule) (count : 1 < m.atomCount) (rows : m.neighborOrder = [])
    (valid : m.admissible? = true) : coreTree? m 1 [] =
      RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 1) := by
  simp [coreTree?,count,RingRecordAdmission.from_bonds m rows,valid]

theorem source_tree : coreTree? molecule 1 [] = some view := by
  rw [at_root molecule (by decide) rfl (by decide +kernel),occurrences]

theorem isotope_tree : coreTree? isotopeControl 1 [] = some view := by
  rw [at_root isotopeControl (by decide) rfl (by decide +kernel),isotope_occurrences]

end Rule1bStagedTree
assert_kernel_only Rule1bStagedTree.occurrences
assert_kernel_only Rule1bStagedTree.source_tree
assert_kernel_only Rule1bStagedTree.isotope_tree
