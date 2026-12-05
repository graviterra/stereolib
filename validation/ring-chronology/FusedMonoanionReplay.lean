import FusedSkeletonRecognition
import FluorenylVacancyReplay

namespace FusedMonoanionReplay
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine FusedVacancyWeights RetainedRingMatchings
open private molecule from IndenylVacancyReplay
open private raw from FluorenylVacancyReplay

private abbrev Form := Nat × List Edge

private def allForms (edges : List Edge) (n : Nat) : List Form :=
  (census edges n).zipIdx.flatMap fun (ds,v) => ds.map (v,·)

private def phenalenylPair (l r : Form) (rev : Bool) : RawMolecule := Id.run do
  let atoms (atSite : Nat) (f : Form) := (List.range 13).map fun i =>
    if i == f.1 then
      let d := phenalenyl.countP (fun (a,b) => a == i || b == i)
      ({element := .C,charge := -1,explicitHydrogens? := some (3-d-(if i == atSite then 1 else 0))} : AtomSpec)
    else .aliphatic .C
  let ring (off : Nat) (f : Form) : List RawBond := phenalenyl.map fun (a,b) =>
    (⟨a+off,b+off,if containsUndirectedEdge f.2 a b then .double else .single⟩ : RawBond)
  let bonds : List RawBond := ring 0 l ++ ring 14 r ++ [⟨1,13,.single⟩,⟨13,16,.single⟩,⟨13,27,.single⟩]
  let m : RawMolecule := {
    atoms := atoms 1 l ++ [.aliphatic .C] ++ atoms 2 r ++ [.aliphatic .O],
    bonds := if rev then bonds.reverse.map (fun b => ⟨b.target,b.source,b.kind⟩) else bonds}
  return m.withExplicitHydrogens

private def verify (m : RawMolecule) (center left right oxygen : Nat) : IO Unit := do
  unless m.stereochemicalAdmissible? && m.valenceOK? do throw (IO.userError "invalid input")
  let [h] := (((m.writtenNeighbors center).erase left).erase right).erase oxygen | throw (IO.userError "carbinol H")
  let geometry (mirror : Bool) : SpatialConfiguration := ⟨(List.range m.atomCount).map (fun i =>
    let p : CartesianPoint3 := if i == left then ⟨-2,-1,0⟩ else if i == right then ⟨2,-1,0⟩
      else if i == oxygen then ⟨1,1,1⟩ else if i == h then ⟨-1,1,-1⟩ else ⟨0,0,0⟩
    if mirror then p.reflectX else p)⟩
  unless ringFused1966Arms? m [center] left right == some (.first 1 false) &&
      ringFused1966Tetrahedral? m (geometry false) center == some .R &&
      ringFused1966Tetrahedral? m (geometry true) center == some .S do
    throw (IO.userError s!"fused carbinol {m.atomCount}, expected right senior at II, R/S")

private def graphControls : IO Unit := do
  for (edges,n,expected,nAutos) in [(indenyl,9,[1,3],2),(fluorenyl,13,[0],2),(phenalenyl,13,[1,3,5,7,9,11,12],6)] do
    let adj := containsUndirectedEdge edges
    let vs := List.range n
    let autos := RingMancudePositions.skeletonOrders adj adj vs vs []
    unless autos.length == nAutos && autos.all (fun p => (expected.filterMap (fun i => p[i]?)).all expected.contains) do
      throw (IO.userError s!"source automorphisms {n}: {autos.length}")
    for shift in List.range n do
      let f (v : Nat) := 101+7*((2*v+shift)%n)
      let vs := ((List.range n).map f).reverse
      let renamed := edges.reverse.map (fun (a,b) => (f b,f a))
      let want := vs.filter (expected.map f).contains
      unless ringFusedMonoanion1966Sites? renamed vs == some want do
        throw (IO.userError s!"renumbering {n} {shift}")
  -- A second benzene fused on the six-membered side of indene.
  let near := indenyl ++ [(5,9),(9,10),(10,11),(11,12),(12,6)]
  for (edges,n) in [(near,13),(perimeter 9 ++ [(0,3)],9),(phenalenyl ++ [(1,5)],13)] do
    unless (ringFusedMonoanion1966Sites? edges (List.range n)).isNone do
      throw (IO.userError s!"accepted altered skeleton {n}")

#eval show IO Unit from do
  graphControls
  let ind := allForms indenyl 9
  let flu := allForms fluorenyl 13
  let cp := allForms (perimeter 5) 5
  let ph := allForms phenalenyl 13
  for rev in [false,true] do
    for (l,i) in ind.zipIdx do verify (molecule l ind[(i+3)%ind.length]! rev) 9 1 12 19
    for (l,i) in flu.zipIdx do verify (raw l cp[i%cp.length]! rev) 9 1 12 19
    for (l,i) in ph.zipIdx do verify (phenalenylPair l ph[(i+3)%ph.length]! rev) 13 1 16 27
  IO.println s!"{ind.length} indenyl, {flu.length} fluorenyl and {ph.length} phenalenyl drawings in both bond orders. Right arm senior at II, R (mirror S). 35 sparse renumberings, three near-match controls."

end FusedMonoanionReplay
