import TetraStereo.Engine.RingRationalLeaves
import OutwardEtherReturn

namespace RationalLeafReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneRefinement RingRationalLeaves

private def drawings : List (List (Nat × Nat)) := [
  [(4,9),(5,6),(7,8),(0,1),(2,3)],
  [(4,5),(6,7),(8,9),(0,1),(2,3)],
  [(5,6),(7,8),(0,9),(1,2),(3,4)]]

/-- A fused six/six ring with P adjacent to the fusion carbon 4.
The methyl attachment is the root and fluorine is carried by SiH₂. -/
private def fused (ds : List (Nat × Nat)) : RawMolecule :=
  let atoms := (List.range 13).map fun i => AtomSpec.aliphatic <|
    if i == 3 then .P else if i == 11 then .Si else if i == 12 then .F else .C
  let ring := ((List.range 10).map fun i => (i,(i+1)%10)) ++ [(4,9)]
  let bonds := ring.map fun (i,j) =>
    (⟨i,j,if containsUndirectedEdge ds i j then .double else .single⟩ : RawBond)
  ({atoms,bonds := bonds ++ [⟨10,0,.single⟩,⟨2,11,.single⟩,⟨11,12,.single⟩]} : RawMolecule).withExplicitHydrogens

private def pyridyl (mass : Option Nat) (left right : Bool) : RawMolecule :=
  let atoms := (List.range 15).map fun i =>
    let a := AtomSpec.aliphatic (if i == 3 || i == 9 then .N else if i == 14 then .F else .C)
    if mass == some i then {a with isotope? := some 13} else a
  let ring (start : Nat) (flip : Bool) := (List.range 6).map fun i =>
    (⟨start+i,start+(i+1)%6,if (i%2 == 0) != flip then .double else .single⟩ : RawBond)
  ({atoms,bonds := [⟨0,1,.double⟩,⟨0,2,.single⟩,⟨0,8,.single⟩,⟨1,14,.single⟩] ++ ring 2 left ++ ring 8 right} : RawMolecule).withExplicitHydrogens

/-- Exchange corresponding ring atoms and their explicit hydrogens. -/
private def swapArm (i : Nat) : Nat :=
  if 2 ≤ i && i < 8 then i+6 else if 8 ≤ i && i < 14 then i-6
  else if 16 ≤ i && i < 20 then i+4 else if 20 ≤ i && i < 24 then i-4 else i

/-- Check the involution on all atoms, bonds and non-bonds. Only the
localized conjugated ring edges are identified across Kekulé drawings. -/
private def exchange (m : RawMolecule) : Bool :=
  let idx := List.range m.atomCount
  let ring := m.localizedMancudeEdges
  let kind (i j : Nat) := if containsUndirectedEdge ring i j then 4 else m.bondOrder i j
  m.atomCount == 24 && ring.length == 12 && idx.all fun i =>
    swapArm i < m.atomCount && swapArm (swapArm i) == i && m.atomAt? i == m.atomAt? (swapArm i) &&
    idx.all fun j => kind i j == kind (swapArm i) (swapArm j)

/-- Symmetry control on this numbered scaffold: remove just the two
attachment isotope labels and verify the exchange on the entire molecule.
A head isotope difference is then the first possible Rule 2 distinction. -/
private def symmetricHeadOrder? (m : RawMolecule) : Option Ordering := do
  let a ← m.atomAt? 2
  let b ← m.atomAt? 8
  guard (a.element == .C && b.element == .C)
  let plain := {m with atoms := (m.atoms.set 2 {a with isotope? := none}).set 8 {b with isotope? := none}}
  guard (exchange plain)
  return compare (a.isotope?.getD 12) (b.isotope?.getD 12)

open private ether from OutwardEtherReturn
open private duplicateSlots from TetraStereo.Engine.RingAuxiliaryClosureChoice

/-- Both CH₂ branches have the same rational table. One terminates in a
ring-oxygen copy, the other in a real O⁻. -/
private def etherKeys := do
  let m := ether 1
  return (← arm compareCanonicalBranchKeys m [0,1] 2, ← arm compareCanonicalBranchKeys m [0,1] 3)

private def obstructed (a b : CanonicalBranchKey) :=
  compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a == .eq &&
  duplicateSlots a != duplicateSlots b

#eval show IO Unit from do
  let some (x,y) := etherKeys | throw (IO.userError "ether keys")
  unless obstructed x y do throw (IO.userError "ether obstruction missing")
  IO.println "charged ether: identical complete atomic tables with different duplicate flags"

  for (ds,i) in drawings.zipIdx do
    let m := fused ds
    let some b := (m.writtenNeighbors 4).find? (fun b => m.bondOrder 4 b == 2) | throw (IO.userError "double")
    let some k := arm compareCanonicalBranchKeys m [10] 0 | throw (IO.userError "fused key")
    let r := observations 1 k
    unless m.stereochemicalAdmissible? && (m.mancudeRule1aLabelAuthoritative? 4 b).map canonicalLabelValue == some 9 &&
        r.contains ([9,6],true) && r.contains ([9,14],false) && !reconstructs 0 [k] && reconstructs 1 [k] do
      throw (IO.userError "fused-ring collision changed")
    IO.println s!"fused {i+1}: admitted={m.stereochemicalAdmissible?} mean={(m.mancudeRule1aLabelAuthoritative? 4 b).map canonicalLabelValue} copy9/C={r.contains ([9,6],true)} F/Si={r.contains ([9,14],false)} depth0={reconstructs 0 [k]} depth1={reconstructs 1 [k]}"
  for l in [false,true] do
    for r in [false,true] do
      for mass in [none,some 2,some 8] do
        let m := pyridyl mass l r
        let some a := arm compareCanonicalBranchKeys m [0] 2 | throw (IO.userError "pyridyl key")
        let [h] := ((m.writtenNeighbors 1).erase 0).erase 14 | throw (IO.userError "alkene H")
        let z := bond (rank? 0 m) ⟨0,1,2,8,14,h,true⟩ false false
        let some b := arm compareCanonicalBranchKeys m [0] 8 | throw (IO.userError "second pyridyl key")
        let rule1b := compareSparseCanonicalLayers compareRule1bRootDistance a.rule1b b.rule1b
        let drawingOrder := if l == r then Ordering.eq else if l then .lt else .gt
        let massOrder := if mass == some 2 then Ordering.gt else if mass == some 8 then .lt else .eq
        let expected := drawingOrder.then massOrder
        let symmetry := symmetricHeadOrder? m
        unless rule1b == drawingOrder && symmetry == some massOrder &&
            m.stereochemicalAdmissible? && exchange m == mass.isNone &&
            (observations 0 a).contains ([13/2],true) && RingAlkeneSphereAudit.raw? m [0] 2 8 == some .tied &&
            rank? 0 m [0] 2 8 == some expected && z == label true expected .gt do
          throw (IO.userError s!"pyridyl control failed: {l}/{r} {repr mass} exchange={exchange m}")
        IO.println s!"pyridyl {l}/{r} isotope={repr mass}: admitted={m.stereochemicalAdmissible?} duplicate13/2={(observations 0 a).contains ([13/2],true)} atomic={repr (RingAlkeneSphereAudit.raw? m [0] 2 8)} rule1b={repr rule1b} exchange={exchange m} order={repr (rank? 0 m [0] 2 8)} same-face={repr z} symmetry-control={repr (symmetry.bind (fun o => label true o .gt))}"

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem ether_certificate : (etherKeys.map fun (a,b) => obstructed a b) = some true := by
  decide +kernel

theorem ether_all_depths {a b} (keys : etherKeys = some (a,b)) (depth : Nat) :
    reconstructs depth [a,b] = false := by
  have ob := ether_certificate
  simp [keys,obstructed] at ob
  exact no_depth ob.1 ob.2 depth

end RationalLeafReplay
assert_kernel_only RationalLeafReplay.ether_all_depths
