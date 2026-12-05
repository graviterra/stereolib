import TetraStereo.Engine.RingMancudeConstitution
import RationalLeafReplay
import AlkeneRefinementReplay
import AlkeneValenceReplay

namespace MancudeConstitutionReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingMancudeConstitution
open private pyridyl fused drawings from RationalLeafReplay
open private octyl octylCoords decyl decylCoords from AlkeneRefinementReplay
open private bridge from AlkeneValenceReplay

private def geometry (m : RawMolecule) (opposite : Bool) : SpatialConfiguration :=
  let y : ℚ := if opposite then -1 else 1
  ⟨(List.range m.atomCount).map fun i => match i with
    | 0 => ⟨0,0,0⟩ | 1 => ⟨2,0,0⟩ | 2 => ⟨-1,1,0⟩ | 8 => ⟨-1,-1,0⟩
    | 14 => ⟨3,y,0⟩ | 15 => ⟨3,-y,0⟩ | _ => ⟨0,0,1⟩⟩

/-- Independent compilation of the original drawn graph using the stored
attachment-distance observer, followed by the existing full-key comparator. -/
private def attached? (m : RawMolecule) (h : List Nat) (a b : Nat) := do
  let key (i : Nat) := do
    let n ← RingChemicalPriority.occurrence? m (h ++ [i])
    RingAlkeneRefinement.build compareCanonicalBranchKeys m rule1bRootDistanceObservation (m.atomCount+1) n
  return compareCanonicalBranchKeys (← key a) (← key b)

/-- Bis(2-hydroxyphenyl)methanol (Figure 5 of Hanson et al.). -/
private def phenol (mass : Option Nat) (l r : Bool) : RawMolecule :=
  let atoms := (List.range 16).map fun i =>
    let a := AtomSpec.aliphatic (if i ≥ 13 then .O else .C)
    if mass == some i then {a with isotope? := some 13} else a
  let ring (v : Nat) (flip : Bool) := (List.range 6).map fun i =>
    (⟨v+i,v+(i+1)%6, if (i%2 == 0) != flip then .double else .single⟩ : RawBond)
  ({atoms,bonds := [⟨0,1,.single⟩,⟨0,7,.single⟩,⟨0,13,.single⟩,⟨2,14,.single⟩,⟨8,15,.single⟩] ++
    ring 1 l ++ ring 7 r} : RawMolecule).withExplicitHydrogens

private def tetraGeometry (m : RawMolecule) (mirror : Bool) : SpatialConfiguration :=
  let sign : ℚ := if mirror then -1 else 1
  ⟨(List.range m.atomCount).map fun i => match i with
    | 1 => ⟨sign,1,1⟩ | 7 => ⟨sign,-1,-1⟩ | 13 => ⟨-sign,1,-1⟩ | 16 => ⟨-sign,-1,1⟩
    | _ => ⟨0,0,0⟩⟩

#eval show IO Unit from do
  for l in [false,true] do
    for r in [false,true] do
      for isotope in [none,some 2,some 8,some 4,some 10] do
        let m := pyridyl isotope l r
        let want := if isotope.isNone then Ordering.eq else if isotope == some 2 || isotope == some 4 then .gt else .lt
        let some x := prepare? m | throw (IO.userError "pyridyl intake")
        let o := x.rank? [0] 2 8
        unless x.copies.length == 12 && o == some want && attached? m [0] 2 8 == o do
          throw (IO.userError s!"priority: {repr isotope} {repr o}")
        for opposite in [false,true] do
          let g := geometry m opposite
          let wantZ := RingAlkeneRefinement.label (!opposite) want .gt
          unless ringMancudeConstitutionalAlkene? m g 0 1 == wantZ && ringMancudeConstitutionalAlkene? m g 1 0 == wantZ do
            throw (IO.userError s!"face: {repr isotope} {opposite}")
        IO.println s!"pyridyl {l}/{r} isotope={repr isotope}: {repr o}, same-face={repr (x.alkene? (geometry m false) 0 1)}"
  for l in [false,true] do
    for r in [false,true] do
      for mass in [none,some 1,some 7] do
        let m := phenol mass l r
        let want := if mass.isNone then Ordering.eq else if mass == some 1 then .gt else .lt
        let g := tetraGeometry m false
        let mirror := tetraGeometry m true
        let expected (coords : SpatialConfiguration) := if want == .eq then none else
          RingDonorGeometry.stableHand? m (fun i => coords.positions[i]?) 0
            (if want == .gt then [13,1,7,16] else [13,7,1,16])
        let h := ringMancudeConstitutionalTetrahedral? m g 0
        let other := ringMancudeConstitutionalTetrahedral? m mirror 0
        unless ringMancudeConstitutionalRank? m [0] 1 7 == some want && attached? m [0] 1 7 == some want &&
            h == expected g && other == expected mirror && h.isSome == mass.isSome &&
            (h != other) == mass.isSome do throw (IO.userError "diphenol rank or physical hand")
        IO.println s!"bis(2-hydroxyphenyl)methanol {l}/{r} isotope={repr mass}: {repr h}, mirror={repr other}"
  let some first := drawings.head? | throw (IO.userError "empty drawing list")
  let some reference := prepare? (fused first) | throw (IO.userError "fused reference")
  let some k := reference.arm? [10] 0 | throw (IO.userError "fused reference key")
  for ds in drawings do
    let some x := prepare? (fused ds) | throw (IO.userError "fused intake")
    unless x.copies.length == 10 && (x.copies.lookup 4).map canonicalLabelValue == some 9 &&
        x.arm? [10] 0 == some k do throw (IO.userError "fused full key changed")
  IO.println "three fused C/P drawings: identical complete ligand key, fusion copy Z=9"
  unless rank? bridge [0] 1 6 == some .gt do throw (IO.userError "ordinary bridge priority lost")
  IO.println "nonmancude bridge: ring-closure arm retains priority"
  for (m,g,p,q) in [(octyl,octylCoords,13,7),(decyl,decylCoords,35,16)] do
    unless alkene? m g p q == some .Z do throw (IO.userError "saved cis fresh-root result changed")
    IO.println s!"saved {p}-{q}: Z at independent roots"

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

/-- The opposite drawings that formerly gave a false Z/E both have equal
complete constitutional priorities. A failed comparison would be `none`. -/
theorem unenriched_ties (left right : Bool) :
    ringMancudeConstitutionalRank? (pyridyl none left right) [0] 2 8 = some .eq := by
  cases left <;> cases right <;> decide +kernel

/-- Derive E/Z directly from the physical carriers in the two formerly
misassigned enriched drawings. -/
theorem opposite_isotopes :
    (let m := pyridyl (some 8) false true
     ringMancudeConstitutionalAlkene? m (geometry m false) 0 1) = some .E ∧
    (let m := pyridyl (some 2) true false
     ringMancudeConstitutionalAlkene? m (geometry m false) 0 1) = some .Z := by
  constructor <;> decide +kernel

end MancudeConstitutionReplay
assert_kernel_only MancudeConstitutionReplay.unenriched_ties
assert_kernel_only MancudeConstitutionReplay.opposite_isotopes
