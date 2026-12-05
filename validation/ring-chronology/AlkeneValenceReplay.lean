import TetraStereo.Engine.RingAlkeneValencePolicy
import TetraStereo.Examples.BlueBookRingDuplicate
import AlkeneRefinementReplay

namespace AlkeneValenceReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneRefinement RingAlkeneUniformOrder
open RingAlkeneValence RingAlkeneValencePolicy RingMixedPrecedence
open private history from TetraStereo.Engine.RingAlkeneRefinement
open private octyl octylCoords decyl decylCoords exportGraph from AlkeneRefinementReplay

private def carbons (z : Nat) := z == 6
private def later := completion numeric compareCanonicalBranchKeys

/-- independent review's pair at the substituted bridgehead, with explicit hydrogens. -/
private def bridge : RawMolecule :=
  let edges := [(0,1),(1,2),(2,3),(3,0),(1,4),(4,5),(5,0),(0,6),(6,7),(7,8),(8,6)]
  ({atoms := List.replicate 9 (.aliphatic .C), bonds := edges.map fun (a,b) => ⟨a,b,.single⟩} : RawMolecule).withExplicitHydrogens

/-- Retain both complete carbon ligands of the Blue Book alcohol. Replace
its OH/H at the carbinol center with =CHD, retaining the carbon numbering. -/
private def alkene (mass : Option Nat) (labelPendant : Bool) (fluorine : Bool) : RawMolecule :=
  let old := TetraStereo.Examples.BlueBookRingDuplicate.molecule
  let atoms := (old.atoms.set 0 (.aliphatic .C)).zipIdx.map fun (a,i) =>
    if mass == some i then (if fluorine then .aliphatic .F else {a with isotope? := some 2})
    else if labelPendant && i == 10 then {a with isotope? := some 13} else a
  {atoms, bonds := old.bonds.map fun b =>
    if b.source == 0 && b.target == 1 then {b with kind := .double}
    else if b.source == 1 && b.target == 26 then {b with source := 0} else b}

private def geom (m : RawMolecule) : SpatialConfiguration :=
  ⟨(List.range m.atomCount).map fun i => match i with
    | 0 => ⟨0,0,0⟩ | 1 => ⟨2,0,0⟩ | 26 => ⟨0,1,0⟩ | 27 => ⟨0,-1,0⟩
    | 2 => ⟨2,1,0⟩ | 10 => ⟨2,-1,0⟩ | _ => ⟨0,0,1⟩⟩

private def checkSaved (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : IO Unit := do
  let some f := frame m g i j | throw (IO.userError "missing saved frame")
  unless fromEnds? m g i j carbons == some .Z && fromEnds? m g j i carbons == some .Z &&
      Layout.entered.read (pair later) m f == some .E do throw (IO.userError "saved return mismatch")
  IO.println s!"saved {i}-{j} graph-domain=true fresh=Z entered=E"

#eval checkSaved octyl octylCoords 13 7
#eval checkSaved decyl decylCoords 35 16

#eval show IO Unit from do
  let one := atomic bridge [0] 1 6
  let full := pair later bridge [0] 1 6
  unless accepts bridge carbons && one == some .eq && full == some .gt do
    throw (IO.userError s!"bridge comparison {repr one} {repr full}")
  IO.println "1-cyclopropylbicyclo[2.2.0]hexane: Rule 1a tie; bridge arm wins by duplicate origin"
  for (mass,fluorine) in [(none,false),(some 26,false),(some 27,false),(some 26,true),(some 27,true)] do
    for labelPendant in [false,true] do
      let m := alkene mass labelPendant fluorine
      let want := mass.map fun i => if i == 26 then AlkeneEZ.Z else .E
      let z := fromRaw? m (geom m) 0 1
      unless accepts m carbons && atomic m [1] 2 10 == some .eq && pair later m [1] 2 10 == some .gt &&
          z == want && fromEnds? m (geom m) 0 1 carbons == want do throw (IO.userError s!"combined ring/isotope reading {repr z}")
      IO.println s!"{if fluorine then "F" else "D"}={repr mass} carbon13-on-pendant={labelPendant} cage > pendant; E/Z={repr z}"
      exportGraph s!"cage-{mass.getD 0}-{fluorine}-{labelPendant}" m (geom m) 0 1

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
private theorem bridge_domain : accepts bridge carbons = true := by decide +kernel
private theorem bridge_order : pair later bridge [0] 1 6 = some .gt := by decide +kernel

theorem bridge_all (p : Policy) : pair (completion p compareCanonicalBranchKeys) bridge [0] 1 6 = some .gt := by
  rw [pair_policy_independent (accepts_domain bridge_domain) p numeric]
  exact bridge_order

private def enriched := alkene (some 26) true false

private theorem heavy_hydrogen : rank RingMixedPrecedence.compare? enriched [0] 26 27 = some .gt := by decide +kernel

private theorem cage_priority : rank RingMixedPrecedence.compare? enriched [1] 2 10 = some .gt := by decide +kernel

theorem enriched_carriers :
    (enriched.writtenNeighbors 0).erase 1 = [26,27] ∧ (enriched.writtenNeighbors 1).erase 0 = [2,10] ∧
    RingMonoalkeneReport.Exocyclic.cisArm? (fun i => (geom enriched).positions[i]?) 0 1 26 27 2 10 =
      some true := by constructor <;> decide +kernel

/-- Closed molecular priorities on the measured frame. Both the isotope and
the cage comparison must resolve, for every mixed precedence and fallback. -/
theorem cage_deuterium_z (p : Policy) (fallback : Later) :
    bond (pair (completion p fallback) enriched) ⟨0,1,26,27,2,10,true⟩ false false = some .Z := by
  have left := rank_ok (policy_extends p fallback) heavy_hydrogen
  have right := rank_ok (policy_extends p fallback) cage_priority
  simp [bond,history,left,right,label,RingEndocyclicClosure.descriptor]

end AlkeneValenceReplay
assert_kernel_only AlkeneValenceReplay.bridge_all
assert_kernel_only AlkeneValenceReplay.cage_deuterium_z
assert_kernel_only AlkeneValenceReplay.enriched_carriers
