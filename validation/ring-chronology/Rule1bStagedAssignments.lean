import Rule1bStagedIsotopes
import TetraStereo.OneCenter.LocalizedMarkedTerminalGaugeSwap

namespace Rule1bStagedAssignments
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open TetraStereo.Examples.BlueBookRingDuplicate (molecule isotopeControl geometry)
open Rule1bStagedTree (view source_tree isotope_tree)
open Rule1bStagedReport (addresses addresses_checked verified)
open Rule1bFocusRegions (reverseOrder branches)
open RingClosureFocusInference (Address)
open private coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
open private orderAt? expectedOrder vertices descriptorAt? from Rule1bFocusRegions
open Rule1bStagedIsotopes (isotope_verified)
open private allObs from Rule1bLigandConflict
open LocalizedGenericMarkedRecalculation (Geometry readback? mirror)
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

/-- Four-ligand order on the raw graph, restricted to its actual focus addresses. -/
private def order? (m : RawMolecule) (p : Address) : Option (List Nat) := do
  let t ← coreTree? m 1 []
  guard (p ∈ vertices m t)
  orderAt? m t p

private theorem order_checked (m : RawMolecule) (root : coreTree? m 1 [] = some view)
    (paths : vertices m view = addresses) (cert : Rule1bFocusRegions.verifies m view = true)
    (p : Address) : order? m p = if p ∈ addresses then some (expectedOrder p) else none := by
  by_cases real : p ∈ vertices m view
  · have hp := real
    rw [paths] at hp
    simp [order?,root,real,hp,guard,Rule1bFocusRegions.molecular_order cert real]
  · have hp := real
    rw [paths] at hp
    simp [order?,root,real,hp,guard]

def handAt? (m : RawMolecule) (p : Address) (g : Geometry) : Option RS :=
  (order? m p).bind (readback? g)

/-- A single orientation measurement suffices at every focus for any coordinates. -/
def handPrediction (p : Address) (g : Geometry) : Option RS :=
  if p ∈ addresses then
    let base := readback? g [0,2,10,26]
    if reverseOrder p then base.map RS.swap else base
  else none

private theorem any_geometry (m : RawMolecule) (root : coreTree? m 1 [] = some view)
    (paths : vertices m view = addresses) (cert : Rule1bFocusRegions.verifies m view = true)
    (p : Address) (g : Geometry) : handAt? m p g = handPrediction p g := by
  rw [handAt?, order_checked m root paths cert]
  by_cases hp : p ∈ addresses
  · cases hr : reverseOrder p <;>
      simp [handPrediction,hp,expectedOrder,hr,LocalizedMarkedTerminalGaugeSwap.readback_swap23 g 0 2 10 26]
  · simp [handPrediction,hp]

theorem all_geometries (p : Address) (g : Geometry) :
    handAt? molecule p g = handPrediction p g ∧
    handAt? isotopeControl p g = handPrediction p g :=
  ⟨any_geometry molecule source_tree addresses_checked verified p g,
   any_geometry isotopeControl isotope_tree addresses_checked isotope_verified p g⟩

/-- Original and reflected readbacks share the same actual native order. -/
def hands? (m : RawMolecule) (p : Address) : Option (RS × RS) := do
  let order ← order? m p
  return (← readback? geometry order, ← readback? (mirror geometry) order)

def prediction (p : Address) : Option (RS × RS) :=
  if p ∈ addresses then
    if reverseOrder p then some (.R,.S) else some (.S,.R)
  else none

private theorem from_verifier (m : RawMolecule) (root : coreTree? m 1 [] = some view)
    (paths : vertices m view = addresses) (cert : Rule1bFocusRegions.verifies m view = true)
    (p : Address) : hands? m p = prediction p := by
  rw [hands?,order_checked m root paths cert]
  by_cases hp : p ∈ addresses
  · simp only [if_pos hp,prediction,expectedOrder]
    cases reverseOrder p <;> decide +kernel
  · simp [prediction,hp]

theorem source_hands (p : Address) : hands? molecule p = prediction p :=
  from_verifier molecule source_tree addresses_checked verified p

theorem isotope_hands (p : Address) : hands? isotopeControl p = prediction p :=
  from_verifier isotopeControl isotope_tree addresses_checked isotope_verified p

theorem totals : addresses.length = 126 ∧ addresses.Nodup ∧
    addresses.countP (fun p => prediction p == some (.S,.R)) = 66 ∧
    addresses.countP (fun p => prediction p == some (.R,.S)) = 60 := by decide +kernel

theorem minimum_tests (tests : List Address) :
    RingClosureFocusRegions.Sufficient (vertices molecule view) (descriptorAt? view) tests ↔
      ∀ p ∈ branches, p ∈ tests := Rule1bFocusRegions.minimal_tests verified tests

theorem conflict :
    (¬ ∃ p ∈ vertices molecule view, ∀ c ∈ allObs, Rule1bLigandConflict.accepts view p c) ∧
    ∀ drop ∈ allObs, ∃ p ∈ vertices molecule view, ∀ c ∈ allObs, c ≠ drop →
      Rule1bLigandConflict.accepts view p c := Rule1bLigandConflict.minimal_four verified

end Rule1bStagedAssignments
assert_kernel_only Rule1bStagedAssignments.source_hands
assert_kernel_only Rule1bStagedAssignments.isotope_hands
assert_kernel_only Rule1bStagedAssignments.totals
assert_kernel_only Rule1bStagedAssignments.minimum_tests
assert_kernel_only Rule1bStagedAssignments.conflict
assert_kernel_only Rule1bStagedAssignments.all_geometries
