import TetraStereo.Engine.RingRationalLigand

/-! A cyclooctene whose two carbon attachments both bear one nitrogen and
two carbon entries in their first outward sphere under the C-bound Kekulé
drawing. The pyridyl duplicate distinguishes them immediately. -/
namespace RationalLigandArms
open TetraStereo.OneCenter TetraStereo.Engine RingRationalLigand

private def molecule (alternate : Bool) : RawMolecule := Id.run do
  let ring := (List.range 8).map fun i =>
    (⟨i,(i+1)%8,if i == 0 then .double else .single⟩ : RawBond)
  let pyridine := (List.range 6).map fun i =>
    (⟨10+i,10+(i+1)%6,if (i%2 == 0) != alternate then .double else .single⟩ : RawBond)
  let m : RawMolecule := {
    atoms := (List.range 16).map fun i => .aliphatic (if i == 9 || i == 11 then .N else .C)
    bonds := ring ++ [⟨7,8,.single⟩,⟨7,9,.single⟩,⟨0,10,.single⟩] ++ pyridine }
  return m.withExplicitHydrogens

private def firstSphere (m : RawMolecule) (v : Nat) : Option (List (List Nat × ℚ)) := do
  let t ← table? m 1 [0,1] 0 v false
  t[1]?

private def check (m : RawMolecule) : IO Unit := do
  unless firstSphere m 10 == some [([0],7),([1],13/2),([2],6)] &&
      firstSphere m 7 == some [([0],7),([1],6),([2],6)] do
    throw (IO.userError "incorrect first distinguishing sphere or address")
  for v in [7,10] do
    let some k := RingEndocyclicClosure.armKey? m [1,0] v
      | throw (IO.userError "production arm refused")
    unless table? m (m.atomCount+1) [0,1] 0 v false == some (RawMolecule.mapCanonicalAtomicLayers k.rule1a) do
      throw (IO.userError "full positional tables differ")
  unless armOrder? m 1 0 10 7 == some .gt && armOrder? m 1 0 7 10 == some .lt do
    throw (IO.userError "incorrect arm priority")

#eval show IO Unit from do
  for alternate in [false,true] do
    let m := molecule alternate
    for bondsReversed in [false,true] do
      for rowsReversed in [false,true] do
        check {m with
          bonds := if bondsReversed then m.bonds.reverse.map (fun b => {b with source := b.target, target := b.source}) else m.bonds
          neighborOrder := (List.range m.atomCount).map fun i =>
            if rowsReversed then (m.writtenNeighbors i).reverse else m.writtenNeighbors i}
  IO.println "Eight presentations passed. Pyridyl [7,13/2,6] outranks ring [7,6,6]. All 16 full arm tables agree."
end RationalLigandArms
