import TetraStereo.Engine.RingAlkeneValencePolicy

namespace AlkeneValenceSweep
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneRefinement RingAlkeneUniformOrder
open RingAlkeneValence RingAlkeneValencePolicy RingMixedPrecedence

/-- A seeded ring, optionally bridged, with an alkyl or fluoroalkyl arm
and an optional ether oxygen. Atom indices are local to this generator. -/
private def model (r length : Nat) (bridge oxygen fluorine : Bool) : RawMolecule := Id.run do
  let atoms := (List.range (r+length)).map fun i =>
    AtomSpec.aliphatic (if oxygen && i == 3 then .O else if fluorine && i+1 == r+length then .F else .C)
  let ring := (List.range r).map fun i => (i,(i+1)%r)
  let chain := (List.range length).map fun j => (if j == 0 then 0 else r+j-1,r+j)
  let edges := ring ++ chain ++ (if bridge then [(2,r-1)] else [])
  return ({atoms, bonds := edges.map fun (a,b) => ⟨a,b,if a == 0 && b == 1 then .double else .single⟩} :
    RawMolecule).withExplicitHydrogens

private def coords (m : RawMolecule) (r : Nat) : SpatialConfiguration :=
  ⟨(List.range m.atomCount).map fun i => if i == 0 then ⟨0,0,0⟩ else if i == 1 then ⟨2,0,0⟩
    else if i == r-1 then ⟨0,1,0⟩ else if i == r then ⟨0,-1,0⟩
    else if i == 2 then ⟨2,1,0⟩ else if (m.writtenNeighbors 1).contains i then ⟨2,-1,0⟩ else ⟨0,0,1⟩⟩

#eval show IO Unit from do
  let mut seed := 20261204
  let next := fun s => (48271*s)%2147483647
  let mut disagreement := 0
  let mut ze := 0
  let mut casesSeen : List (Nat × Nat × Bool × Bool × Bool) := []
  for _ in List.range 64 do
    seed := next seed
    let r := 6+seed%7
    seed := next seed
    let length := 1+seed%14
    seed := next seed
    let bridge := seed%2 == 0
    let oxygen := (seed/2)%2 == 0
    let fluorine := (seed/4)%2 == 0
    let m := model r length bridge oxygen fluorine
    let g := coords m r
    let some f := frame m g 0 1 | throw (IO.userError "missing generated frame")
    unless accepts m carbonOrOxygen && accepts (RingAlkeneConfiguration.withoutAxisPi m 0 1) carbonOrOxygen do
      throw (IO.userError "generated graph outside valence domain")
    let read := fun l p => Layout.read l (pair (completion p compareCanonicalBranchKeys)) m f
    for l in [Layout.fresh,.entered,.leftEntered,.rightEntered,.suppressed] do
      let z := read l numeric
      unless z.isSome && read l copyFirst == z && read l realFirst == z do
        throw (IO.userError s!"mixed policy discrepancy at seed {seed}")
    unless fromEnds? m g 1 0 carbonOrOxygen == read .fresh numeric do throw (IO.userError "axis reversal mismatch")
    if read .fresh numeric != read .entered numeric then
      disagreement := disagreement+1
      IO.println s!"return-sensitive r={r} arm={length} bridge={bridge} oxygen={oxygen} fluorine={fluorine}"
    if read .fresh numeric == some .Z then ze := ze+1
    casesSeen := (r,length,bridge,oxygen,fluorine)::casesSeen
  unless casesSeen.dedup.length == 63 && disagreement == 4 && ze == 56 do throw (IO.userError "seeded suite changed")
  IO.println s!"seed=20261204; graphs=64; distinct inputs={casesSeen.dedup.length}; layouts=5; policies=3; fresh Z/E={ze}/{64-ze}; fresh/entered divergences={disagreement}"

end AlkeneValenceSweep
