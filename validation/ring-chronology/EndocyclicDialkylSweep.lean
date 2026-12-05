import EndocyclicOppositeAlkyl

/-! Compare written dialkylcycloalkenes, their hydrogen expansions and
both measured faces at a matched quaternary fork. -/
namespace EndocyclicDialkylSweep
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open RingAlkeneConfiguration

/-- The far attachment and the near fork's three children have stable
indices. Every additional carbon is attached by one single bond. -/
def skeleton (r a b c e : Nat) : RawMolecule := Id.run do
  let mut bonds : Array RawBond := #[]
  for v in [:r] do bonds := bonds.push ⟨v,(v+1)%r,if v == 0 then .double else .single⟩
  let fork := 2*r-2
  for v in [r:fork+1] do bonds := bonds.push ⟨if v == r then 0 else v-1,v,.single⟩
  let far := fork+4
  for j in [1:4] do bonds := bonds.push ⟨fork,fork+j,.single⟩
  bonds := bonds.push ⟨1,far,.single⟩
  let mut next := far+1
  for (parent,count) in [(far,a),(fork+1,b),(fork+2,c),(fork+3,e)] do
    for _ in [:count] do
      bonds := bonds.push ⟨parent,next,.single⟩
      next := next+1
  return {atoms := List.replicate next (.aliphatic .C),bonds := bonds.toList}

private def controls (m : RawMolecule) (r : Nat) (cis : Bool) : SpatialConfiguration := Id.run do
  let mut g := List.replicate m.atomCount (⟨0,0,0⟩ : CartesianPoint3)
  g := g.set 1 ⟨1,0,0⟩
  g := g.set (r-1) ⟨0,1,0⟩
  g := g.set r ⟨0,-1,0⟩
  g := g.set 2 ⟨1,if cis then 1 else -1,0⟩
  g := g.set (2*r+2) ⟨1,if cis then -1 else 1,0⟩
  return ⟨g⟩

private def check (r a b c e : Nat) : IO Unit := do
  let m := (skeleton r a b c e).withExplicitHydrogens
  let some ring := RingEndocyclicClosure.armKey? m [0] (r-1) | throw (IO.userError "ring key")
  let some pendant := RingEndocyclicClosure.armKey? m [0] r | throw (IO.userError "near alkyl")
  let some otherRing := RingEndocyclicClosure.armKey? m [1] 2 | throw (IO.userError "far ring")
  let some otherArm := RingEndocyclicClosure.armKey? m [1] (2*r+2) | throw (IO.userError "far alkyl")
  let nearWins := max b (max c e) < a
  let farWins := a ≤ 1
  let cmp := compareSparseCanonicalLayers compareCIPAtomicLabel
  for n in [:r+2] do
    unless cmp (ring.rule1a.take n) (pendant.rule1a.take n) ==
        (if n ≤ r then .eq else if nearWins then .gt else .lt) do
      throw (IO.userError s!"sphere {n} at {(r,a,b,c,e)}")
  unless RingEndocyclicClosure.rule1a ring pendant == (if nearWins then .gt else .lt) &&
      RingEndocyclicClosure.rule1a otherRing otherArm == (if farWins then .gt else .lt) do
    throw (IO.userError s!"full orders at {(r,a,b,c,e)}")
  let same := nearWins == farWins
  let cis := endpointRootedBond? m (controls m r true) 0 1
  let transRead := endpointRootedBond? m (controls m r false) 1 0
  unless cis == some (if same then .Z else .E) && transRead == some (if same then .E else .Z) do
    throw (IO.userError s!"face at {(r,a,b,c,e)}: {repr cis} {repr transRead}")
  IO.println s!"{r}\t{a}\t{b}\t{c}\t{e}\t{r+1}\t{if nearWins then "ring" else "alkyl"}\t{if farWins then "ring" else "alkyl"}\t{if same then "Z" else "E"}\t{if same then "E" else "Z"}"

#eval show IO Unit from do
  IO.println "ring_size\tfar_degree\tnear_1\tnear_2\tnear_3\tfirst_sphere\tnear_senior\tfar_senior\tcis\ttrans"
  for r in [4,6,8,10,12] do
    for a in [:4] do
      for b in [:4] do
        let pairs := if r == 8 then (List.range 4).flatMap fun c => (List.range 4).map fun e => (c,e)
          else [(0,0),(2,1)]
        for (c,e) in pairs do check r a b c e

end EndocyclicDialkylSweep
