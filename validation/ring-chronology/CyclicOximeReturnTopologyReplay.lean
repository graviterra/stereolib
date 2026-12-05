import CyclicOximeReturnTotal
import RingReturnPresence
import CyclicOximeCouplingReplay

namespace CyclicOximeReturnTopologyReplay
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingAlkeneAuxiliary
open CyclicOximeReturnTotal
open private raw forked from CyclicOximePair
open private nested rotate from CyclicOximeCouplingReplay

private def verify (mol : RawMolecule) (r cut : Nat) : IO Unit := do
  let base := mol.withExplicitHydrogens
  let m := rotate base cut
  let move := fun i => (i + base.atomCount - cut % base.atomCount) % base.atomCount
  let c := r/2
  let k := c-1
  unless (RingCyclicOxime.frame? m (move 0) (move r)).isSome do
    throw (IO.userError s!"reader rejected ring {r}")
  for ascending in [true,false] do
    let branch := (List.range k).map fun i => if ascending then c+1+i else c-1-i
    let path := (branch ++ [0]).map move
    let a := move (if ascending then r-1 else 1)
    let b := move (if ascending then 1 else r-1)
    let find := discover? m (move c) path
    let compareRays := fun x y => coreRayComparison? m (move c) path x y [] []
    unless (find a b k).isSome && (find b a k).isNone && (find a b (k+1)).isNone &&
        compareRays a b == some .gt && compareRays b a == some .lt do
      throw (IO.userError s!"incorrect topology or ordering for {r}/{cut}/{ascending}")

#eval show IO Unit from do
  for r in [4,6,8,10,12,14,16] do
    for cut in [0,r-1] do
      verify (raw r (r/2) true) r cut
      verify (forked r 1 2) r cut
      verify (nested r (r/2-1) 2 3) r cut
  IO.println "42 cyclic oxime presentations, 84 directed returns. Both routes gave live > closure and the inverse comparison gave closure < live. The structural checker rejected all 84 swapped inputs and all 84 overlong stems."

end CyclicOximeReturnTopologyReplay
