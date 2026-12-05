import CyclicOximeCorrelation
import CyclicOximePair

namespace CyclicOximeCouplingReplay
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCyclicOxime
open private raw forked coords from CyclicOximePair

/-- Move any chosen atom to the head of the atom table, retaining every
bond and its endpoints. Exercises odd and even relistings of local rays. -/
private def rotate (m : RawMolecule) (byAtoms : Nat) : RawMolecule :=
  let n := m.atomCount
  let k := byAtoms % n
  let move := fun i => (i+n-k) % n
  let indices := List.range n
  {atoms := m.atoms.drop k ++ m.atoms.take k,
   bonds := m.bonds.map fun b => ⟨move b.source,move b.target,b.kind⟩,
   neighborOrder := (indices.drop k ++ indices.take k).map fun i => (m.writtenNeighbors i).map move}

private def verify (mol : RawMolecule) (ring : Nat) (same : Bool) (cuts : List Nat) : IO Unit := do
  let base := mol.withExplicitHydrogens
  let n := base.atomCount
  for cut in cuts do
    let m := rotate base cut
    let p := (n-cut%n)%n
    let q := (ring+n-cut%n)%n
    let expected : Coupling := ⟨same,same⟩
    unless ringCyclicOximeCoupling? m p q == some expected &&
        ringCyclicOximeCoupling? m q p == some expected do
      throw (IO.userError s!"coupling failed for ring {ring} cut {cut} expected {repr expected}")

private def appendChain (mol : RawMolecule) (parent length : Nat) : RawMolecule :=
  let start := mol.atomCount
  let edges := (List.range length).map fun i =>
    (⟨if i == 0 then parent else start+i-1,start+i,.single⟩ : RawBond)
  {mol with atoms := mol.atoms ++ List.replicate length (.aliphatic .C), bonds := mol.bonds ++ edges}

/-- A quaternary fork with two identical branched children. The third
child and the depth of the two equivalent branches vary independently. -/
private def nested (r stem twinLength otherLength : Nat) :=
  let base := raw r (stem+1) false
  let root := base.atomCount-1
  let branch := fun (m : RawMolecule) =>
    let chain := appendChain m root twinLength
    let endAtom := chain.atomCount-1
    appendChain (appendChain chain endAtom 1) endAtom 1
  appendChain (branch (branch base)) root otherLength

private def checkNested (r stem a b : Nat) : IO Unit := do
  let sample := nested r stem a b
  let same := decide (stem+1 < r/2)
  verify sample r same [r/2]
  let m := sample.withExplicitHydrogens
  for mirror in [false,true] do
    let some g := coords m r true true mirror | throw (IO.userError "missing nested coordinates")
    let bond := if same != mirror then .seqCis else .seqTrans
    let atom := if mirror then .S else .R
    unless ringCyclicOximeReport? m g r 0 == some ⟨r/2,bond,atom⟩ do
      throw (IO.userError s!"nested fork {r}/{stem}/{a}/{b}: {mirror}")

#eval show IO Unit from do
  for r in [4,6,8,10,12] do
    for t in List.range (r/2+1) do
      verify (raw r (t+1) false) r (decide (t+1 < r/2)) [0,r/2,r+3]
  for r in [4,6,8,10] do
    for t in List.range (r/2+1) do
      for forks in [2,3] do verify (forked r (t+1) forks) r (decide (t+1 < r/2)) [0,r/2,r+3]
  for r in [4,6,8] do
    for stem in [r/2-2,r/2-1] do
      for twinLength in [1,2] do
        for otherLength in [1,3] do checkNested r stem twinLength otherLength
  let bare := (raw 6 0 false).withExplicitHydrogens
  unless (ringCyclicOximeCoupling? bare 0 6).isNone do throw (IO.userError "unsubstituted ring assigned")
  IO.println "24 nested quaternary pendants with equivalent branched children: 48 graph predictions and 48 spatial reports matched on both sides of the predicted threshold."
  IO.println "61 constitutions, three atom numberings and both C=N query directions: 366 graph-only predictions matched the stem threshold on both OH faces. Unsubstituted cyclohexanone oxime gave no coupled prediction."

end CyclicOximeCouplingReplay
