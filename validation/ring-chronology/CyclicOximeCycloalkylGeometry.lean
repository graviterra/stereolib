import CyclicOximeBondPrediction
import CyclicOximeRawAuxiliaryReplay

namespace CyclicOximeCycloalkylGeometry
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine
open private coords from CyclicOximePair
open private secondRing from CyclicOximeRawAuxiliaryReplay

private def check (r t size : Nat) : IO Unit := do
  let m := (secondRing r t size).withExplicitHydrogens
  let some cert := RingCycloalkylPendant.check? m (r/2) (r+2) | throw (IO.userError "no pendant reflection")
  unless cert.cycle.arc.length+1 == size && cert.cycle.tether.length == t do
    throw (IO.userError "incorrect cycle or tether length")
  let some f := RingCyclicOxime.frame? m 0 r | throw (IO.userError "missing oxime frame")
  let crossed := decide (r/2-1 ≤ t)
  for oh in [false,true] do
    for hand in [false,true] do
      for mirror in [false,true] do
        let some g := coords m r oh hand mirror | throw (IO.userError "no coordinates")
        let right := (oh == hand) != mirror
        let expected : RingCyclicOxime.Report :=
          ⟨r/2,if right != crossed then .seqCis else .seqTrans,if right then .R else .S⟩
        unless f.read? m g == some expected do
          throw (IO.userError s!"wrong descriptor at r={r} t={t} size={size} OH={oh} hand={hand} mirror={mirror}")
        if oh && hand && !mirror then
          unless ringCyclicOximeReport? m g 0 r == some expected &&
              ringCyclicOximeReport? m g r 0 == some expected do
            throw (IO.userError "public endpoint or reversed query disagrees")
          let flat := g.positions.set f.oxygen ⟨6,0,0⟩
          unless (f.read? m ⟨flat⟩).isNone do throw (IO.userError "collinear OH was assigned")

private def methylAt (m : RawMolecule) (v : Nat) :=
  {m with atoms := m.atoms ++ [AtomSpec.aliphatic .C], bonds := ⟨v,m.atomCount,.single⟩ :: m.bonds}

private def controls : IO Unit := do
  let parent := secondRing 6 1 6
  let tip := 9
  let labelled := {parent with atoms := parent.atoms.set (tip+1) {AtomSpec.aliphatic .C with isotope? := some 13}}
  let fused := {parent with bonds := ⟨tip+1,tip+4,.single⟩ :: parent.bonds}
  let marked := {parent with atoms := parent.atoms.set tip {AtomSpec.aliphatic .C with tetrahedral? := some .anticlockwise}}
  let antipodal := (methylAt parent (tip+3)).withExplicitHydrogens
  unless (ringCyclicOximeCoupling? antipodal 0 6) == some ⟨true,true⟩ do
    throw (IO.userError "missing antipodal pendant coupling")
  for mol in [methylAt parent (tip+1),labelled,fused,marked] do
    let m := mol.withExplicitHydrogens
    unless (RingCycloalkylPendant.check? m 3 8).isNone && (ringCyclicOximeCoupling? m 0 6).isNone do
      throw (IO.userError "unsupported tagged, substituted or bridged cycle was admitted")

#eval show IO Unit from do
  let mut count := 0
  for r in [4,6,8,10,12,14,16] do
    let k := r/2-1
    for t in [k-1,k,k+1] do
      for size in [3,6] do
        check r t size
        count := count+1
  for size in [4,5,7,8] do
    check 6 2 size
    count := count+1
  controls
  IO.println s!"{count} two-ring oximes, {8*count} OH-face, hand and mirror combinations, {2*count} public endpoint readings and {count} degenerate OH controls passed. The antipodal control gave the predicted coupling. The four off-center, tagged, isotope or bridged controls were refused."

end CyclicOximeCycloalkylGeometry
