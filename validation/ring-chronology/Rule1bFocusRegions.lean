import Rule1bFocusInference
import TetraStereo.Engine.RingClosureFocusRegions
import TetraStereo.Examples.BlueBookRingDuplicate

namespace Rule1bFocusRegions
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open RingClosureFocusRegions
open RingClosureFocusInference (Address)
open TetraStereo.Examples.BlueBookRingDuplicate (molecule geometry isotopeControl)
open private armAt? realPaths from Rule1bFocusInference
open private coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
open LocalizedGenericMarkedRecalculation (readback? mirror)

/-- Compare all four ligand keys on one fixed C-1 digraph. Leave ties and
missing keys unassigned. The oxygen and hydrogen must retain their places. -/
private def orderAt? (m : RawMolecule) (v : CanonicalSourceTree) (f : Address) : Option (List Nat) := do
  let key := armAt? m v (1 :: f)
  let o ← key 0
  let a ← key 2
  let b ← key 10
  let h ← key 26
  guard ([a,b].all fun k => compareCanonicalBranchKeys? o k == some .gt &&
                              compareCanonicalBranchKeys? k h == some .gt)
  match ← compareCanonicalBranchKeys? a b with
  | .gt => return [0,2,10,26]
  | .lt => return [0,10,2,26]
  | .eq => none

private def vertices (m : RawMolecule) (v : CanonicalSourceTree) :=
  (realPaths (m.atomCount+3) v).map List.tail

/-- Relative addresses of the three edges below C-10 on the way to the
three cyclopropyl substituents. -/
def branches : List Address := [[10,11],[10,16],[10,21]]

def reverseOrder (p : Address) := branches.any fun b => decide (b <+: p)

private def expectedOrder (p : Address) :=
  if reverseOrder p then [0,10,2,26] else [0,2,10,26]

/-- Reconstruct all twelve origin addresses from the saved molecular paths.
If a C-10 origin is nearer than a cage origin, the best duplicate on C-10
beats a cage duplicate. All six cage duplicates have the same origin. -/
def nearerOnTen? (f : Address) : Option Bool := do
  let cage ← TetraStereo.Examples.BlueBookRingDuplicate.closureInventory? 2
  let chains ← TetraStereo.Examples.BlueBookRingDuplicate.closureInventory? 10
  return chains.any fun (q,e) => cage.any fun (p,d) =>
    (RingClosureOriginBisector.cut (q.take (e+1)) (p.take (d+1))).wins (1::f)

theorem nearest_origin (p : Address) : nearerOnTen? p = some (reverseOrder p) := by
  have h := TetraStereo.Examples.BlueBookRingDuplicate.complete_closures
  rw [nearerOnTen?,h.1]
  dsimp only [Bind.bind,Option.bind]
  rw [h.2]
  let test (x : Nat) := (RingClosureOriginBisector.Cut.wins ⟨some [1,10,x],true⟩ (1 :: p))
  let six (b : Bool) := [b,b,b,b,b,b].any id
  change some ([six (test 11),six (test 11),six (test 16),six (test 16),
    six (test 21),six (test 21)].any id) = some (reverseOrder p)
  simp [six,test,reverseOrder,branches,RingClosureOriginBisector.Cut.wins]

/-- This is an executable certificate check for the native reader. -/
def verifies (m : RawMolecule) (v : CanonicalSourceTree) : Bool :=
  let vs := vertices m v
  (vs.all fun p => orderAt? m v p == some (expectedOrder p)) &&
    ((vs.all fun p => vs.contains p.dropLast) && boundaries vs reverseOrder == branches &&
     ([] :: branches).all vs.contains)

theorem molecular_order {m : RawMolecule} {v : CanonicalSourceTree} (checked : verifies m v = true)
    {p : Address} (real : p ∈ vertices m v) :
    orderAt? m v p = some (expectedOrder p) :=
by
  simp only [verifies,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at checked
  exact checked.1 _ real

private def descriptorAt? (v : CanonicalSourceTree) (p : Address) := do
  readback? geometry (← orderAt? molecule v p)

theorem molecular_descriptor {v : CanonicalSourceTree} (checked : verifies molecule v = true)
    {p : Address} (real : p ∈ vertices molecule v) :
    descriptorAt? v p = some (if reverseOrder p then RS.R else RS.S) := by
  simp only [descriptorAt?,molecular_order checked real,expectedOrder]
  cases reverseOrder p <;> decide +kernel

/-- Every classifier of the full descriptor that obtains its focus
information only through prefix tests must test each of the three edges. -/
theorem minimal_tests {v : CanonicalSourceTree} (checked : verifies molecule v = true) (tests : List Address) :
    Sufficient (vertices molecule v) (descriptorAt? v) tests ↔ ∀ p ∈ branches, p ∈ tests := by
  have facts := checked
  simp only [verifies,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,beq_iff_eq] at facts
  have census := facts.2.1
  have closed : Closed (vertices molecule v) := fun p i h => by simpa using census.1 _ h
  rw [← census.2,← sufficient_iff _ _ _ closed]
  have same {f g : Address} (hf : f ∈ vertices molecule v) (hg : g ∈ vertices molecule v) :
      descriptorAt? v f = descriptorAt? v g ↔ reverseOrder f = reverseOrder g := by
    rw [molecular_descriptor checked hf,molecular_descriptor checked hg]
    cases reverseOrder f <;> cases reverseOrder g <;> decide
  exact ⟨fun ok f hf g hg agree => (same hf hg).mp (ok f hf g hg agree),
    fun ok f hf g hg agree => (same hf hg).mpr (ok f hf g hg agree)⟩

private def report (m : RawMolecule) (tag : String) : IO Unit := do
  let some v := coreTree? m 1 [] | throw (IO.userError "C-1 digraph")
  let vs := vertices m v
  unless verifies m v do throw (IO.userError "native focus certificate")
  let rows ← vs.mapM fun p => do
    let some order := orderAt? m v p | throw (IO.userError s!"unassigned {p}")
    let some a := readback? geometry order | throw (IO.userError "unreadable geometry")
    let some b := readback? (mirror geometry) order | throw (IO.userError "unreadable mirror")
    unless b == a.swap do throw (IO.userError "mirror")
    return (p,a)
  let read := fun p => rows.lookup p
  let regions := boundaries vs read
  unless vs.all (fun p => read (locate regions p) == read p) do throw (IO.userError "focus compression")
  unless regions == branches && vs.length == 126 do throw (IO.userError s!"unexpected boundaries {regions}")
  let s := rows.countP (fun r => r.2 == .S)
  unless s == 66 do throw (IO.userError "unexpected S count")
  IO.println s!"{tag}: {vs.length} real focuses, S={s}, R={vs.length-s}, changed edges below C-1={regions}."

#eval show IO Unit from do
  report molecule "Blue Book P-92.2.2 Example 1"
  report isotopeControl "Carbon-13 at C-10, carbon-12 at C-2"
end Rule1bFocusRegions
assert_kernel_only Rule1bFocusRegions.molecular_order
assert_kernel_only Rule1bFocusRegions.molecular_descriptor
assert_kernel_only Rule1bFocusRegions.nearest_origin
assert_kernel_only Rule1bFocusRegions.minimal_tests
