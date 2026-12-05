import EndocyclicDialkylSweep

/-! Shift a single terminal methyl attachment between two sites on
an octene ring scaffold and keep every indexed Cartesian point fixed. -/
namespace EndocyclicMethylMove
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneConfiguration
open EndocyclicDialkylSweep
open private controls from EndocyclicDialkylSweep

def beforeMove := skeleton 8 0 1 0 0
def afterMove := skeleton 8 1 0 0 0

/-- The last heavy bond changes its parent from 15 to 18. Its child 19,
all atom IDs, all other heavy bonds and the elemental formula coincide. -/
theorem single_attachment :
    beforeMove.atoms = afterMove.atoms ∧ beforeMove.atoms = List.replicate 20 (.aliphatic .C) ∧
    beforeMove.bonds.dropLast = afterMove.bonds.dropLast ∧
    beforeMove.bonds.getLast? = some ⟨15,19,.single⟩ ∧ afterMove.bonds.getLast? = some ⟨18,19,.single⟩ ∧
    beforeMove.withExplicitHydrogens.atoms = afterMove.withExplicitHydrogens.atoms ∧
    beforeMove.withExplicitHydrogens.atomCount = 58 := by decide +kernel

private def label : Option AlkeneEZ → String
  | some .Z => "Z" | some .E => "E" | none => "unassigned"

#eval show IO Unit from do
  let m := beforeMove.withExplicitHydrogens
  let n := afterMove.withExplicitHydrogens
  IO.println "attachment\tring_face\tfresh\tentered\tpreferred"
  for cis in [true,false] do
    let coords := controls m 8 cis
    let mut sameFrame := none
    for (graph,moved) in [(m,false),(n,true)] do
      let some report := RingAlkeneConfiguration.fromRaw? graph coords 0 1 | throw (IO.userError "missing frame")
      if let some prev := sameFrame then
        unless prev == report.frame do throw (IO.userError "frame changed")
      sameFrame := some report.frame
      let some ratings := report.cip? | throw (IO.userError "missing ranks")
      let fresh := endpointRootedBond? graph coords 0 1
      let stable := if cis then AlkeneEZ.E else .Z
      let predicted := if moved then (if cis then AlkeneEZ.Z else .E) else stable
      let preferred := match report.preferred? with
        | some (.assigned d) => some d
        | _ => none
      unless fresh == some predicted && ratings.independent == predicted &&
          ratings.bothEntered == stable && preferred == (if moved then none else some stable) do
        throw (IO.userError s!"mismatch {moved} {cis} {repr report}")
      IO.println s!"{if moved then "18" else "15"}\t{if cis then "cis" else "trans"}\t{label fresh}\t{label (some ratings.bothEntered)}\t{label preferred}"

end EndocyclicMethylMove
assert_kernel_only EndocyclicMethylMove.single_attachment
