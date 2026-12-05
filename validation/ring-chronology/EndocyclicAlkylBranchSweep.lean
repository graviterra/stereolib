import EndocyclicAlkylBranch

/-! Replay the full written graphs across the return boundary. Each case
decodes both ranking keys at every depth and reads the geometric descriptor. -/
namespace EndocyclicAlkylBranchSweep
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open RingAlkeneConfiguration

private def molecule (r pos arms i j : Nat) : RawMolecule := Id.run do
  let mut bonds : Array RawBond := #[]
  for v in [:r] do
    bonds := bonds.push ⟨v,(v+1)%r,if v == 0 then .double else .single⟩
  for v in [:pos] do
    bonds := bonds.push ⟨if v == 0 then 0 else r+v-1,r+v,.single⟩
  let fork := r+pos-1
  for v in [:arms] do bonds := bonds.push ⟨fork,r+pos+v,.single⟩
  let mut next := r+pos+arms
  for (v,n) in [(r+pos,i),(r+pos+1,j)] do
    for _ in [:n] do
      bonds := bonds.push ⟨v,next,.single⟩
      next := next+1
  let m : RawMolecule := {atoms := List.replicate next (.aliphatic .C), bonds := bonds.toList.reverse}
  return m.withExplicitHydrogens

private def check (r pos arms i j : Nat) : IO Unit := do
  let m := molecule r pos arms i j
  unless supported m do throw (IO.userError "unsupported graph")
  let some x := RingEndocyclicClosure.armKey? m [0] (r-1) | throw (IO.userError "ring arm")
  let some y := RingEndocyclicClosure.armKey? m [0] r | throw (IO.userError "pendant arm")
  let sphere := min r (pos+1) + (if pos+1 == r && arms == 2 then 1 else 0)
  let sign := if r-1 < pos then Ordering.gt else .lt
  let cmp := compareSparseCanonicalLayers compareCIPAtomicLabel
  for n in [:sphere+2] do
    unless cmp (x.rule1a.take n) (y.rule1a.take n) == (if n < sphere then .eq else sign) do
      throw (IO.userError s!"first sphere for {(r,pos,arms,i,j,n)}")
  unless RingEndocyclicClosure.rule1a x y == sign do throw (IO.userError "full keys")
  let some frame := frame? m 0 1 | throw (IO.userError "missing frame")
  let mut g := List.replicate m.atomCount (⟨0,0,0⟩ : CartesianPoint3)
  g := g.set 1 ⟨1,0,0⟩
  g := g.set frame.val.leftRing ⟨0,1,0⟩
  g := g.set frame.val.leftOther ⟨0,-1,0⟩
  g := g.set frame.val.rightRing ⟨1,1,0⟩
  g := g.set frame.val.rightOther ⟨1,-1,0⟩
  let cis := endpointRootedBond? m ⟨g⟩ 0 1
  let other := (g.set frame.val.rightRing ⟨1,-1,0⟩).set frame.val.rightOther ⟨1,1,0⟩
  let transRead := endpointRootedBond? m ⟨other⟩ 1 0
  -- A triangle shares its only exterior ring atom between both ends.
  -- Moving this point also moves the near ligand, invalidating that frame.
  let afterSwap := if frame.val.leftRing == frame.val.rightRing then none
    else some (if sign == .gt then AlkeneEZ.E else .Z)
  unless cis == some (if sign == .gt then .Z else .E) && transRead == afterSwap do
    throw (IO.userError s!"geometry {(r,pos,arms,i,j)}: {repr cis} {repr transRead}")
  IO.println s!"{r}\t{pos}\t{arms}\t{i}\t{j}\t{sphere}\t{if sign == .gt then "ring" else "pendant"}"

#eval show IO Unit from do
  IO.println "ring_size\tfork_sphere\tforward_carbons\tchild_1_carbons\tchild_2_carbons\tfirst_difference\tsenior"
  for r in [3,4,6,8,10,12] do
    for pos in List.range' 1 (r+1) do
      for arms in [2,3] do
        let pairs := if pos+1 == r then (List.range 4).flatMap fun i => (List.range 4).map fun j => (i,j)
          else [(0,0),(3,2)]
        for (i,j) in pairs do check r pos arms i j

end EndocyclicAlkylBranchSweep
