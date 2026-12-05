import TetraStereo.Engine.RingOriginForbiddenPrefixes
import OriginMetricSpiro

namespace OriginPrefixDomain
open TetraStereo.OneCenter TetraStereo.Engine RingOriginForbiddenPrefixes
open private input? from OriginMetricSpiro

/-- Coordinates and explicit graph from the existing OriginOrderDomain regression. -/
private def boron : RawMolecule × SpatialConfiguration :=
  let m : RawMolecule := {
    atoms := [.C,.B,.B,.O,.S,.F,.C,.F,.Cl,.Br].map AtomSpec.aliphatic
    bonds := [(0,1),(0,2),(1,2),(1,3),(3,4),(4,2),(0,5),(0,6),(6,7),(6,8),(6,9)].map
      (fun (a,b) => ⟨a,b,.single⟩) }
  let coords : List CartesianPoint3 := [⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨2,1,0⟩,⟨1,2,1⟩,
    ⟨0,0,1⟩,⟨-1,-1,-1⟩,⟨-2,-1,-1⟩,⟨-1,-2,-1⟩,⟨-1,-1,-2⟩]
  (m,⟨coords⟩)

private def replay (name : String) (fixture : RawMolecule × SpatialConfiguration) (expected : List Address) (total outside active : Nat) : IO Unit := do
  let some i := LocalizedChemicalRing.admitRawSpatial? fixture.1 fixture.2 | throw (IO.userError "admission")
  let some r := (List.finRange i.certified.certified.input.molecule.atomCount)[0]? | throw (IO.userError "root")
  let ps := origins i r
  let bs := forbidden ps
  let mut tested := 0
  let mut excluded := 0
  let mut blockedSites := []
  for f in RingActiveDistanceSchedule.sites i do
    if f.val.root == r && f.val.node.provenance == .realAtom then
      let path := f.val.node.history.reverse.map Fin.val
      let allowed := bs.all fun p => !decide (p <+: path)
      unless allowed == RingOriginOrderCheck.focus f do throw (IO.userError s!"all-pairs mismatch at {path}")
      tested := tested + 1
      unless allowed do
        excluded := excluded + 1
        if RingEligibleGraph.candidate (RingPyramidalPublication.eligible i) r f then
          blockedSites := path :: blockedSites
  unless bs.length == expected.length && expected.all (fun p => bs.contains p) do
    throw (IO.userError "unexpected minimal forbidden prefixes")
  unless tested == total && excluded == outside && blockedSites.length == active &&
      check i r == blockedSites.isEmpty do throw (IO.userError "schedule mismatch")
  IO.println s!"{name} origins={ps} forbidden={bs}"
  IO.println s!"real focuses checked={tested} outside domain={excluded} excluded eligible={blockedSites.reverse}"

#eval show IO Unit from do
  replay "boron" boron [[0,1],[0,2]] 20 14 0
  let some spiro := input? | throw (IO.userError "spiro molfile")
  replay "spiro" spiro [[0,1],[0,2],[0,5],[0,6]] 39 38 12

end OriginPrefixDomain
