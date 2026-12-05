import CyclicOximePendantPublic
import TetraStereo.Engine.PublicAPI

namespace CyclicOximeOffCenter
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingAlkeneAuxiliary
open LocalizedGenericMarkedRecalculation (readback?)
open private secondRing from CyclicOximeRawAuxiliaryReplay
open private methylAt from CyclicOximeCycloalkylGeometry
open private coords from CyclicOximePair
open private rotate from CyclicOximeCouplingReplay
open private molecule from CycloalkylRelativeControl
open private coordinates from CyclicOximePendantPublic

private def sample (ring tether size offset : Nat) :=
  let e := ring+2+tether
  (methylAt (secondRing ring tether size) (e+offset)).withExplicitHydrogens

/-- Place the pendant carbons on a parabola in one plane. Invert the
attachment determinant by moving its H through the plane of its other three
ligands. Independently exchange the faces of the distal methyl and H. -/
private def pose? (m : RawMolecule) (r t size offset : Nat)
    (oh wedge near far reflect : Bool) : Option SpatialConfiguration := do
  let cfg ← coords m r oh wedge false
  let e := r+2+t
  let f := e+offset
  let hyd := fun v => (m.writtenNeighbors v).filter (fun a => m.atomZAt a == 1)
  let [h] := hyd e | none
  let [j] := hyd f | none
  let origin ← cfg.positions[e]?
  let parent ← cfg.positions[if t == 0 then r/2 else e-1]?
  let positions := (List.range size).foldl (fun ps k =>
    ps.set (e+k) ⟨origin.x+k,origin.y+k*k,origin.z⟩) cfg.positions
  let distal ← positions[f]?
  let z : ℚ := if far then 1 else -1
  let positions := positions.set h {parent with z := parent.z + (if near then 1 else -1)}
    |>.set (e+size) {distal with z := distal.z+z} |>.set j {distal with z := distal.z-z}
  return ⟨if reflect then positions.map CartesianPoint3.reflectX else positions⟩

private def verify (r t size offset : Nat) (thorough : Bool) : IO Nat := do
  let m := sample r t size offset
  let arm := (List.range (r/2)).map (·+1)
  let stem := (List.range (t+1)).map (r+2+·)
  let some main := invariantDonorOrder? m 0 arm [(0,r)] | throw (IO.userError "no main donor order")
  let some entry := invariantDonorOrder? m 0 (arm++stem) [(0,r)] | throw (IO.userError "no entry order")
  let mut count := 0
  for near in [false,true] do
    for far in (if thorough then [false,true] else [true]) do
      for wedge in (if thorough then [false,true] else [true]) do
        for oh in [false,true] do
          for reflect in [false,true] do
            let some cfg := pose? m r t size offset oh wedge near far reflect | throw (IO.userError "pose")
            let g := fun i => cfg.positions[i]?
            let some a := readback? g main | throw (IO.userError "flat donor")
            let some b := readback? g entry | throw (IO.userError "flat attachment")
            let z := (a == b) == oh
            let atom : RS := if (oh == wedge) != reflect then .R else .S
            let cut := if reflect then 7 else 0
            let move := fun i => (i+m.atomCount-cut)%m.atomCount
            let geom := SpatialConfiguration.mk (cfg.positions.drop cut ++ cfg.positions.take cut)
            let p := move 0
            let n := move r
            let expected : RingOximeLikePair.Report := ⟨move (r/2),.alkene (if z then .Z else .E),atom⟩
            let actual := ringCyclicOximeConfiguration? (rotate m cut) geom (if far then p else n) (if far then n else p)
            unless actual == some expected do throw (IO.userError s!"{r}/{t}/{size}/{offset}, {near}/{far}/{wedge}/{oh}/{reflect}: {repr actual} expected {repr expected}")
            count := count+1
  return count

private def controls : IO Unit := do
  let m := sample 4 0 6 2
  let some g := pose? m 4 0 6 2 true true true true false | throw (IO.userError "control coordinates")
  let [fh] := (m.writtenNeighbors 8).filter (fun a => m.atomZAt a == 1) | throw (IO.userError "distal H")
  let some methyl := g.positions[12]? | throw (IO.userError "methyl")
  for positions in [g.positions.set fh methyl,g.positions.set 5 ⟨6,0,0⟩,g.positions.dropLast] do
    unless (ringCyclicOximeConfiguration? m ⟨positions⟩ 0 4).isNone do throw (IO.userError "unresolved geometry was assigned")
  unless (ringCyclicOximeReport? m g 0 4).isNone do throw (IO.userError "ordinary bond emitted a seq descriptor")
  for reflect in [false,true] do
    let cfg := coordinates true true reflect
    let some legacy := ringCyclicOximeReport? molecule cfg 0 4 | throw (IO.userError "antipodal fixture")
    unless ringCyclicOximeConfiguration? molecule cfg 4 0 ==
        some ⟨legacy.center,.enantiomorphicDoubleBond legacy.bond,legacy.atom⟩ do
      throw (IO.userError "unified query changed a Rule 5 result")

#eval show IO Unit from do
  let mut count := 0
  for (r,t,s,k,full) in [(4,0,6,1,true),(4,0,6,2,true),(6,1,5,1,false),
      (6,2,5,2,false),(8,1,8,3,false),(6,0,6,4,false)] do
    count := count + (← verify r t s k full)
  controls
  IO.println s!"{count} off-center E/Z and R/S joint reports across six scaffolds. Both OH sides, attachment hands, distal hands, main hands, reflections, endpoint orders and atom relabeling exercised. Antipodal seqCis/seqTrans retained; flat, collinear and truncated inputs refused."

end CyclicOximeOffCenter
