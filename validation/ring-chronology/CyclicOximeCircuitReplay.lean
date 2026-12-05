import CyclicOximeCircuitReader
import CyclicOximeCouplingReplay

namespace CyclicOximeCircuitReplay
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingAlkeneAuxiliary
open CyclicOximeCircuitReader
open private raw forked from CyclicOximePair
open private nested rotate from CyclicOximeCouplingReplay

private def cyclopropyl (r : Nat) : RawMolecule :=
  let m := raw r 3 false
  {m with bonds := ⟨r+2,r+4,.single⟩ :: m.bonds}

private def oxygenTail (r : Nat) : RawMolecule :=
  let m := raw r 3 false
  {m with atoms := m.atoms.set (r+4) (.aliphatic .O)}

private def isotopeTail (r : Nat) : RawMolecule :=
  let m := raw r 2 false
  {m with atoms := m.atoms.set (r+3) {AtomSpec.aliphatic .C with isotope? := some 13}}

private def verify (mol : RawMolecule) (r cut : Nat) (outside : Bool) : IO Unit := do
  let base := mol.withExplicitHydrogens
  let m := rotate base cut
  let move := fun a => (a + base.atomCount - cut % base.atomCount) % base.atomCount
  let carbon := move 0
  let nitrogen := move r
  if (RingCyclicOxime.frame? m carbon nitrogen).isSome == outside then
    throw (IO.userError "unexpected frame admission")
  let mut seen := []
  for direction in [true,false] do
    let some proof := fromBonds? m carbon nitrogen direction | throw (IO.userError s!"no raw proof at {r}/{cut}/{direction}")
    let x := proof.val
    unless x.donor == move (r/2) && x.path.length == r/2 && x.path.getLast? == some carbon &&
        coreRayComparison? m x.donor x.path x.incoming x.outgoing [] [] == some .gt &&
        coreRayComparison? m x.donor x.path x.outgoing x.incoming [] [] == some .lt do
      throw (IO.userError s!"independent production replay disagrees at {repr x}")
    seen := x.incoming :: seen
  unless seen.Perm [move 1,move (r-1)] do throw (IO.userError "both queries followed the same arm")

#eval show IO Unit from do
  for r in [4,6,8,10,12,14,16] do
    for cut in [0,r-1] do
      verify (raw r (r/2) true) r cut false
      verify (forked r 1 2) r cut false
      verify (nested r (r/2-1) 2 3) r cut false
      verify (cyclopropyl r) r cut false
      verify (oxygenTail r) r cut true
      verify (isotopeTail r) r cut true
  let extra := raw 6 2 false
  let diene := {extra with bonds := extra.bonds.map (fun b => if b.target == 9 then {b with kind := .double} else b)}
  for (m,r) in [(raw 5 1 false,5),(raw 6 0 false,6),(diene,6)] do
    for dir in [true,false] do
      unless (fromBonds? m.withExplicitHydrogens 0 r dir).isNone do throw (IO.userError "negative control certified")
  IO.println "84 presentations, 168 directed returns certified from raw bonds. All direct and inverse comparisons agreed. All 14 cyclopropyl presentations acquired frames. The 28 isotope-labelled or oxygenated controls stayed outside the frame reader. Unequal arms, missing pendant and an extra double bond were rejected in both directions."

end CyclicOximeCircuitReplay
