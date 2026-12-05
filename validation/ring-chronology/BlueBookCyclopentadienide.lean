import OddMancudeVacancy
import TetraStereo.Engine.PublicAPI

namespace BlueBookCyclopentadienide
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand

/-- The ring after the carbinol center carries the anion. With two anions
the two substituents are constitutionally identical. -/
private def rawPair (n k : Nat) (left : Option Nat) (right : Nat) (reversed : Bool := false) : RawMolecule := Id.run do
  let ringAtoms (size : Nat) (vac : Option Nat) := (List.range size).map fun i =>
    if vac == some i then ({element := .C,charge := -1, explicitHydrogens? := some (if i == 0 then 0 else 1)} : AtomSpec) else .aliphatic .C
  let ring (base size : Nat) (vac : Option Nat) := (List.range size).map fun i =>
    let double := match vac with
      | none => i == 0 || i == 3
      | some v => ((i+size-v)%size)%2 == 1
    (⟨base+i,base+((i+1)%size),if double then .double else .single⟩ : RawBond)
  let atoms := ringAtoms n left ++ [.aliphatic .C] ++ ringAtoms k (some right) ++ [.aliphatic .O]
  let bonds := ring 0 n left ++ ring (n+1) k (some right) ++ [⟨0,n,.single⟩,⟨n,n+1,.single⟩,⟨n,n+k+1,.single⟩]
  return {atoms,bonds := if reversed then bonds.reverse.map (fun b => ⟨b.target,b.source,b.kind⟩) else bonds}

private def drawing (m : RawMolecule) (n k h : Nat) (mirror : Bool) : SpatialConfiguration := Id.run do
  let points := (List.range m.atomCount).map fun i =>
    let p : CartesianPoint3 := if i == 0 then ⟨-2,-1,0⟩ else if i == n+1 then ⟨2,-1,0⟩
      else if i == n+k+1 then ⟨1,1,1⟩ else if i == h then ⟨-1,1,-1⟩ else ⟨0,0,0⟩
    if mirror then p.reflectX else p
  return ⟨points⟩

private def checkSource (v : Nat) (rev : Bool) : IO Unit := do
  let m := (rawPair 5 5 none v rev).withExplicitHydrogens
  let [h] := (((m.writtenNeighbors 5).erase 0).erase 6).erase 11 | throw (IO.userError "carbinol H")
  let some arm := RingMancudePositions.arm? m [5] 6 | throw (IO.userError s!"missing anion table {v}: {repr m.localizedMancudeEdges}, sums {repr ((List.range 5).map fun i => m.incidentBondOrderSum (i+6))}, valence {m.stereochemicalAdmissible?}, pi {repr ((List.range 5).map fun i => m.incidentDoubleBondCount (i+6))}")
  let copyCount := arm.flatten.countP (fun (_,z) => z == 24/5)
  let ranked := RingMancudePositions.priorityOrder? m 5
  let original := ringMancudePositionTetrahedral? m (drawing m 5 5 h false) 5
  let mirror := ringMancudePositionTetrahedral? m (drawing m 5 5 h true) 5
  unless ringMancudePositionArms? m [5] 0 6 == some (.first 1 true) && copyCount == 9 &&
    (arm.getD 1 []).map Prod.snd == [6,6,24/5] && ranked == some [11,0,6,h] &&
    original == some .S && mirror == some .R do
    throw (IO.userError s!"published C-6 failed at vacancy {v}: {copyCount} {repr ranked} {repr original} {repr mirror}")
  unless (ringMancudePositionTetrahedral? m ⟨List.replicate m.atomCount ⟨0,0,0⟩⟩ 5).isNone do
    throw (IO.userError "degenerate geometry should defer")

private def equivalent (n v : Nat) : IO Unit := do
  let m := (rawPair n n (some 0) v).withExplicitHydrogens
  let some l := RingMancudePositions.arm? m [n] 0 | throw (IO.userError "missing left arm")
  let some r := RingMancudePositions.arm? m [n] (n+1) | throw (IO.userError "missing right arm")
  unless l == r && ringMancudePositionArms? m [n] 0 (n+1) == some .tied &&
    (RingMancudePositions.priorityOrder? m n).isNone do
    throw (IO.userError s!"spurious priority in two equivalent {n}-rings with vacancy {v}")
  if n == 5 && v == 1 then
    unless RingAlkeneSphereAudit.raw? m [n] 0 (n+1) == some (.first 1 false) do
      throw (IO.userError "legacy vacancy contrast changed")

private def unequal (n k : Nat) : IO Unit := do
  let m := (rawPair n k (some 0) (k-1)).withExplicitHydrogens
  let l := RingMancudePositions.arm? m [n] 0
  let r := RingMancudePositions.arm? m [n] (n+1)
  let firstRows (z : Nat) := (OddMancudeVacancy.attached z []).take 2
  unless l.map (List.take 2) == some (firstRows n) && r.map (List.take 2) == some (firstRows k) &&
      ringMancudePositionArms? m [n] 0 (n+1) == some (.first 1 (k < n)) do
    throw (IO.userError s!"size comparison {n} vs {k}")
  let [h] := (((m.writtenNeighbors n).erase 0).erase (n+1)).erase (n+k+1) | throw (IO.userError "carbinol H")
  let expected : RS := if k < n then .S else .R
  unless ringMancudePositionTetrahedral? m (drawing m n k h false) n == some expected do
    throw (IO.userError s!"size-dependent descriptor {n} vs {k}")

private def substituted (v : Nat) : IO Unit := do
  let base := rawPair 5 5 (some 0) v
  let atoms := if v == 1 then base.atoms.modify 7 (fun a => {a with explicitHydrogens? := some 0}) else base.atoms
  let m := ({base with atoms := atoms ++ [.aliphatic .F], bonds := ⟨7,12,.single⟩ :: base.bonds} : RawMolecule).withExplicitHydrogens
  unless ringMancudePositionArms? m [5] 0 6 == some (.first 2 false) do
    throw (IO.userError s!"fluorinated arm failed at vacancy {v}")

private def fusedControl : IO Unit := do
  let base := rawPair 9 9 (some 1) 1
  let m := ({base with bonds := ⟨12,16,.single⟩ :: base.bonds} : RawMolecule).withExplicitHydrogens
  unless m.stereochemicalAdmissible? && m.valenceOK? && containsUndirectedEdge m.localizedMancudeEdges 12 16 &&
      (RingMancudePositions.arm? m [9] 10).isNone &&
      (RingChemicalPriority.occurrence? m [10,18,17,16,15,14,13,12,11]).isSome &&
      (RingMancudePositions.arm? m [10,18,17,16,15,14,13,12] 11).isNone do
    throw (IO.userError "unreviewed fused odd ring did not defer")

#eval show IO Unit from do
  for v in List.range 5 do
    for rev in [false,true] do checkSource v rev
    substituted v
  fusedControl
  for n in [3,5,7,9,11] do
    for v in List.range n do equivalent n v
    for k in [3,5,7,9,11] do
      unless k == n do unequal n k
  IO.println "Published C-6: S, mirror R, all five placements in both bond orders. 35 equal-arm controls tied; 20 unequal ordered pairs followed the sphere-II size law. All five fluorinated arms won at III; fused anion deferred."

end BlueBookCyclopentadienide
