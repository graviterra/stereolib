import TetraStereo.Engine.RingAlkeneLocality

/-! Compare the sphere formula against full Rule 1a keys on generated
1-(straight alkyl)cycloalkenes. Ring atoms are 0 through r−1, the axis
is 0=1 and the chain starts at r. Hydrogens use the production expander. -/
namespace EndpointRootedAlkylSeries
open TetraStereo.OneCenter TetraStereo.Engine

private def hydrocarbon (r length : Nat) : RawMolecule :=
  let cycle := (List.range r).map fun a =>
    (⟨a,(a+1) % r,if a == 0 then .double else .single⟩ : RawBond)
  let chain := (List.range length).map fun i =>
    (⟨if i == 0 then 0 else r+i-1,r+i,.single⟩ : RawBond)
  let m : RawMolecule := { atoms := List.replicate (r+length) (.aliphatic .C), bonds := cycle ++ chain }
  m.withExplicitHydrogens

/-- Compare the ordered entries on both actual ligand trees. Check that every
earlier sphere ties, the predicted sphere exists on both arms, and that sphere
alone decides in favour of the ring. -/
private def confirmed (r length : Nat) : Bool := Id.run do
  let m := hydrocarbon r length
  unless RingAlkeneConfiguration.supported m do return false
  let some ring := RingEndocyclicClosure.armKey? m [0] (r-1) | return false
  let some alkyl := RingEndocyclicClosure.armKey? m [0] r | return false
  let depth := min r (length+1)
  let cmp := RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel
  let site : RingAlkeneLocality.Site := ⟨m,0,1,r-1,r⟩
  return RingAlkeneLocality.beforeReturnComparison? site (depth-2) == some .eq &&
    RingAlkeneLocality.beforeReturnOrder? site (depth-1) == some .gt &&
    depth ≤ ring.rule1a.length && depth ≤ alkyl.rule1a.length &&
    cmp (ring.rule1a.take (depth-1)) (alkyl.rule1a.take (depth-1)) == .eq &&
    cmp (ring.rule1a.take depth) (alkyl.rule1a.take depth) == .gt

def replay : IO Unit := do
  let rings := List.range' 3 14
  let lengths := List.range' 1 18
  for r in rings do
    for l in lengths do
      unless confirmed r l do throw (IO.userError s!"sphere mismatch for ring {r}, alkyl {l}")
  IO.println s!"{rings.length * lengths.length} molecular comparisons verified"

end EndpointRootedAlkylSeries

def main : IO Unit := EndpointRootedAlkylSeries.replay
