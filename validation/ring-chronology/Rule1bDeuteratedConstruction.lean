import Rule1bReconstructionWitness

namespace Rule1bDeuteratedConstruction
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open TetraStereo.Examples.BlueBookRingDuplicate (molecule)
open Rule1bReconstructedRoots (Reading readAt?)
open private coreTree? source from TetraStereo.Engine.RingAlkeneAuxiliary
open private eleven expanded fork cons_ok from Rule1bReconstructionWitness
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

/-- Replace the two C-11 hydrogen labels by explicit protium and deuterium.
All bonds and the C-1 coordinate frame are inherited from the published example. -/
def labeled : RawMolecule :=
  let atoms := molecule.atoms.set 41 {element := .H, isotope? := some 1}
  {molecule with atoms := atoms.set 42 {element := .H, isotope? := some 2}}

private theorem construct (m : RawMolecule) (r : Nat) (real : r < m.atomCount)
    (rows : m.neighborOrder = []) (valid : m.admissible? = true) : coreTree? m r [] =
    RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot r) := by
  simp [coreTree?,real,RingRecordAdmission.from_bonds m rows,valid]

private theorem tree : coreTree? labeled 11 [] = some eleven := by
  rw [construct labeled 11 (by decide) rfl (by decide +kernel)]
  change RingCoreCopies.occurrenceTree? labeled 70 (source eleven) = some eleven
  apply beq_iff_eq.mp
  change expanded labeled 70 eleven = true
  apply fork
  · decide +kernel
  · repeat' (apply cons_ok; · checkFork)
    rfl

/-- Strict comparisons for every pair in the proposed C-11 order. -/
def rootOrdered? : Option Bool := do
  let v ← coreTree? labeled 11 []
  let keys ← RingAuxiliaryClosureChoice.keysAt? labeled 11 [] .construction v ⟨v,none⟩
  let ranked ← [10,12,42,41].mapM (fun a => keys.lookup a)
  return decide (ranked.Pairwise (fun a b => compareCanonicalBranchKeys? a b = some .gt))

theorem root_order : rootOrdered? = some true := by
  rw [rootOrdered?,tree]
  decide +kernel

def aux? (metric : RingAuxiliaryClosureChoice.Metric) : Option Reading := do
  readAt? labeled 11 (← coreTree? labeled 11 []) [10,1] metric

theorem rootward_tie : aux? .construction = some ⟨.rule1b,.R⟩ ∧
    aux? .auxiliary = some ⟨.rule1b,.S⟩ := by
  constructor <;> rw [aux?,tree] <;> decide +kernel

end Rule1bDeuteratedConstruction
assert_kernel_only Rule1bDeuteratedConstruction.root_order
assert_kernel_only Rule1bDeuteratedConstruction.rootward_tie
