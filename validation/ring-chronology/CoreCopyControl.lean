import PendantBondDescriptor
import TetraStereo.Engine.RingCoreDirection

/-! Export identical explicit atoms, charges, edges and exact coordinates
for the two copy policies and independent double-bond labellers. -/
namespace CoreCopyControl
open TetraStereo.OneCenter TetraStereo.Engine
open private PendantBondDescriptor.geometry from PendantBondDescriptor
open private compile? from TetraStereo.Engine.RingMonoalkeneCopyAudit
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open LocalizedGenericMarkedRecalculation (Geometry readback?)

private def acyclic : RawMolecule :=
  let c := AtomSpec.aliphatic .C
  let edges : List (Nat × Nat) := [(1,2),(0,3),(3,4),(4,5),(5,6),(6,7),(6,8),(4,9),
    (0,10),(10,11),(11,12),(12,13),(13,14),(13,15),(11,16)]
  let raw : RawMolecule := {
    atoms := ((List.replicate 17 c).set 9 (.aliphatic .O)).set 16 (.aliphatic .O)
    bonds := ⟨0,1,.double⟩ :: edges.map fun (a,b) => ⟨a,b,.single⟩ }
  raw.withExplicitHydrogens

private def hydrogen (m : RawMolecule) (i : Nat) :=
  ((m.writtenNeighbors i).find? fun a => m.atomZAt a == 1).get!

private def donorOrder? (left once : Bool) : Option (List Nat) := do
  let tree ← comparisonRoot? acyclic 0
  let edge := RingCoreCopies.joins [(0,1)]
  let view := RingCoreCopies.project edge (fun a b => once && edge a b) tree
  RingAlkeneAuxiliary.projectedDonorOrder? acyclic 0 (if left then [3,4] else [10,11]) view

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Both carbinols exchange precisely the two carbon rays when the target
double bond is counted once. Oxygen and explicit hydrogen keep their ranks. -/
theorem acyclic_donor_orders (left once : Bool) :
    donorOrder? left once = some (if left then
      [9, if once then 5 else 3, if once then 3 else 5, hydrogen acyclic 4]
    else
      [16, if once then 12 else 10, if once then 10 else 12, hydrogen acyclic 11]) := by
  cases left <;> cases once <;> decide +kernel

private def acyclicGeometry (equal : Bool) : SpatialConfiguration :=
  let h := hydrogen acyclic
  let points : List CartesianPoint3 := [⟨0,0,0⟩,⟨3,0,0⟩,⟨4,1,0⟩,
    ⟨-1,1,0⟩,⟨-2,2,0⟩,⟨-3,2,1⟩,⟨-4,3,1⟩,⟨-5,3,2⟩,⟨-4,4,0⟩,⟨-1,3,0⟩,
    ⟨-1,-1,0⟩,⟨-2,-2,0⟩,⟨-3,-2,1⟩,⟨-4,-3,1⟩,⟨-5,-3,2⟩,⟨-4,-4,0⟩,⟨-1,-3,0⟩]
  ⟨(List.range acyclic.atomCount).map fun i =>
    let j := if equal && i == h 11 then 16 else if equal && i == 16 then h 11 else i
    if j == h 1 then ⟨4,-1,0⟩ else if j == h 4 then ⟨-3,2,-1⟩ else
    if j == h 11 then ⟨-3,-2,-1⟩ else if hj : j < points.length then points[j] else
    let parent := (acyclic.writtenNeighbors j).head!
    let p := points[parent]?.getD ⟨0,0,0⟩
    let k := ((acyclic.writtenNeighbors parent).filter (fun v => acyclic.atomZAt v == 1)).idxOf j
    ⟨p.x + (if k == 0 then 1/2 else -1/2),p.y + (if k == 1 then 1/2 else -1/2),
      p.z + (if k == 2 then 1/2 else -1/2)⟩⟩

private def label : Option StereoOutcome → String
  | some (.alkene .E) => "E"
  | some (.alkene .Z) => "Z"
  | some (.enantiomorphicDoubleBond .seqTrans) => "seqTrans"
  | some (.enantiomorphicDoubleBond .seqCis) => "seqCis"
  | none => "none"
  | _ => "other"

private def block (name : String) (m : RawMolecule) (g : SpatialConfiguration)
    (donors : List Nat) (near far : Nat) : IO Unit := do
  let geom : Geometry := fun i => g.positions[i]?
  let read := fun once => (compile? m 0 1 once).bind (RingAlkeneAuxiliary.BondPlan.outcome? geom)
  let some tree := comparisonRoot? m 0 | throw (IO.userError "missing complete tree")
  let edge := RingCoreCopies.joins [(0,1)]
  let count := RingCoreDirection.nodes
  let kept := RingCoreCopies.project edge (fun _ _ => false) tree
  let cut := RingCoreCopies.project edge edge tree
  let ds := RingCoreCopies.removableBonds [(0,1)] tree
  unless kept == tree && count tree == count cut + 2 &&
      decide (ds.Perm [(0,1),(1,0)]) do throw (IO.userError "unexpected duplicate locations")
  IO.println s!"CASE {name} {label (read false)} {label (read true)} {count tree} {count cut}"
  for (p,i) in g.positions.zipIdx do
    let toInt := fun (v : ℚ) => (4*v).num
    unless [p.x,p.y,p.z].all (fun v => (4*v).den == 1) do throw (IO.userError "coordinate precision")
    IO.println s!"A {m.atomZAt i} {(m.atoms[i]?.map AtomSpec.charge).get!} {toInt p.x} {toInt p.y} {toInt p.z}"
  for e in m.bonds do IO.println s!"B {e.source} {e.target} {m.bondOrder e.source e.target}"
  for d in donors do
    let rays := m.writtenNeighbors d
    let some h := readback? geom rays | throw (IO.userError "missing tetrahedral hand")
    IO.println ("T " ++ String.intercalate " " ((d::rays++[if h == RS.R then 2 else 1]).map toString))
  let [otherNear] := ((m.writtenNeighbors 0).erase 1).erase near | throw (IO.userError "near ligands")
  let [otherFar] := ((m.writtenNeighbors 1).erase 0).erase far | throw (IO.userError "far ligands")
  unless RingMonoalkeneReport.Exocyclic.cisArm? geom 0 1 near otherNear far otherFar == some true do
    throw (IO.userError "exported carriers must be together in the supplied coordinates")
  IO.println s!"D 0 1 {near} {far} 2"

def replay : IO Unit := do
  for flipped in [false,true] do
    let suffix := if flipped then "-mirror" else ""
    for f in [PendantDonorTransfer.Fork.neutral,.cation] do
      for fluoro in [false,true] do
        let m := PendantDonorTransfer.molecule f fluoro
        let neutral := f == .neutral
        let name := (if neutral then "neutral" else "cation") ++ (if fluoro then "-F" else "-Me")
        block (name++suffix) m (PendantBondDescriptor.geometry m f flipped false false)
          (if neutral then [2,3] else [2]) 4 (if neutral then 16 else 14)
    for equal in [false,true] do
      let g := acyclicGeometry equal
      let coords := if flipped then ⟨g.positions.map CartesianPoint3.reflectX⟩ else g
      block ((if equal then "acyclic-equal" else "acyclic-opposite")++suffix) acyclic coords [4,11] 3 2

end CoreCopyControl
assert_kernel_only CoreCopyControl.acyclic_donor_orders
#eval CoreCopyControl.replay
