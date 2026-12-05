import CyclicOximeAtomOrder
import CyclicOximeCircuitReplay

namespace CyclicOximeAtomOrderReplay
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingMonoalkeneReport.Exocyclic
open CyclicOximeAtomOrder
open private atomOrder? from TetraStereo.Engine.RingCyclicOxime
open private faceSkeleton? from TetraStereo.Engine.RingMonoalkeneReport
open private raw forked from CyclicOximePair
open private nested rotate from CyclicOximeCouplingReplay
open private cyclopropyl oxygenTail isotopeTail from CyclicOximeCircuitReplay

private def carbon13 (m : RawMolecule) (a : Nat) :=
  {m with atoms := m.atoms.set a {AtomSpec.aliphatic .C with isotope? := some 13}}

private def deuterate (m : RawMolecule) (a : Nat) :=
  {m with atoms := m.atoms.set a {AtomSpec.aliphatic .H with isotope? := some 2}}

/-- Expected arm-vs-pendant sign from the methylene counts and terminal
carbon branching in these hydrocarbon pendants. -/
private def verify (m : RawMolecule) (i n : Nat) (expected : Option Ordering) : IO Unit := do
  let some ⟨f,proof⟩ := inspect? m i n | throw (IO.userError s!"reflection or order refused at {i}/{n}")
  if let some cmp := expected then
    unless proof.val == cmp do throw (IO.userError s!"wrong relative pendant order {repr proof.val}, expected {repr cmp}")
  for face in [false,true] do
    let row := answer f proof.val face
    unless row.isSome && row == atomOrder? m f face do throw (IO.userError s!"incorrect tetrahedral order {repr row}")

private def armStages (m : RawMolecule) (d a b : Nat) : Option (Ordering × Ordering × Ordering) := do
  let x ← RingMonoalkeneReport.key? m d a
  let y ← RingMonoalkeneReport.key? m d b
  return (compareSparseCanonicalLayers compareCIPAtomicLabel x.rule1a y.rule1a,
    compareSparseCanonicalLayers compareRule1bRootDistance x.rule1b y.rule1b,
    compareSparseCanonicalLayers compare x.rule2 y.rule2)

/-- Quinuclidine has three equivalent two-methylene bridges from the
bridgehead CH to nitrogen. This exercises the order reader's equality
branch on a physical cage outside the oxime family. -/
private def cage : RawMolecule :=
  let arm := fun a b => ([⟨0,a,.single⟩,⟨a,b,.single⟩,⟨b,7,.single⟩] : List RawBond)
  {atoms := List.replicate 7 (.aliphatic .C) ++ [.aliphatic .N],
   bonds := arm 1 2 ++ arm 3 4 ++ arm 5 6}

#eval show IO Unit from do
  let mut count := 0
  for r in [4,6,8,10,12,14,16] do
    let k := r/2-1
    for t in [k-1,k,k+1] do
      for (mol,expected) in [(raw r (t+1) true,Ordering.gt),
          (forked r (t+1) 2,if t < k then .lt else .gt),(nested r t 2 3,if t < k then .lt else .gt)] do
        let base := mol.withExplicitHydrogens
        for cut in [0,r-1] do
          let move := fun a => (a+base.atomCount-cut)%base.atomCount
          let m := rotate base cut
          -- Reverse only part of the written bond table, keeping connectivity.
          let mixed := {m with bonds := m.bonds.zipIdx.map fun (e,j) =>
            if j%3 == 0 then ⟨e.target,e.source,e.kind⟩ else e}
          verify mixed (move 0) (move r) (some expected)
          count := count+1
    for mol in [cyclopropyl r,oxygenTail r,isotopeTail r] do verify mol.withExplicitHydrogens 0 r none
    let m := (raw r 2 false).withExplicitHydrogens
    let a := r/2-1
    let b := r/2+1
    let one := carbon13 m a
    unless (inspect? one 0 r).isNone && armStages one (r/2) a b == some (.eq,.eq,.gt) do
      throw (IO.userError "single 13C arm did not break the tie in Rule 2")
    let bothC := carbon13 one b
    unless armStages bothC (r/2) a b == some (.eq,.eq,.eq) do throw (IO.userError "matched 13C stages")
    verify bothC 0 r none
    let [x,_] := (m.writtenNeighbors a).filter (fun j => m.atomZAt j == 1) | throw (IO.userError "first CH2")
    let [_,y] := (m.writtenNeighbors b).filter (fun j => m.atomZAt j == 1) | throw (IO.userError "other CH2")
    let hd := deuterate m x
    unless (inspect? hd 0 r).isNone && armStages hd (r/2) a b == some (.eq,.eq,.gt) do
      throw (IO.userError "single deuterium did not break the tie in Rule 2")
    let bothH := deuterate hd y
    unless armStages bothH (r/2) a b == some (.eq,.eq,.eq) do throw (IO.userError "matched D stages")
    verify bothH 0 r none
  let q := cage.withExplicitHydrogens
  let [h] := (q.writtenNeighbors 0).filter (fun j => q.atomZAt j == 1) | throw (IO.userError "bridgehead H")
  let f : RingFace := ⟨0,2,4,1,3,5,h,false,false⟩
  let labelled := carbon13 q 5
  unless q.valenceOK? && q.stereochemicalAdmissible? && pendantComparison? q f == some .eq &&
      pendantComparison? labelled f == some .lt do throw (IO.userError "bridgehead carbon comparison")
  for face in [true,false] do
    unless (atomOrder? q f face).isNone &&
        atomOrder? labelled f face == answer f .lt face do throw (IO.userError "bridgehead classification")
  IO.println s!"{count} numbered or bond-reoriented oxime presentations matched both predicted orders. On 21 additional cyclopropyl, oxygenated and isotope-labelled pendants, both orders matched direct evaluation. Fourteen one-arm isotope edits broke the tie at Rule 2; all fourteen matched two-arm edits restored it. Quinuclidine gave a three-way tie and neither nominated face order. A 13C-labelled third bridge ranked first in both orders."
end CyclicOximeAtomOrderReplay
