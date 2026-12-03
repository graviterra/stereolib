import TetraStereo.Examples.CumuleneRingFamily

namespace CumuleneRingFamily
open TetraStereo.Examples.CumuleneRingFamily TetraStereo.Engine TetraStereo.OneCenter

open private RingAlkeneAuxiliary.incidentAt? RingAlkeneAuxiliary.source RingAlkeneAuxiliary.forwardTree
  from TetraStereo.Engine.RingAlkeneAuxiliary
open private TetraStereo.Examples.CumuleneRingFamily.path TetraStereo.Examples.CumuleneRingFamily.start
  TetraStereo.Examples.CumuleneRingFamily.donor from TetraStereo.Examples.CumuleneRingFamily

open private RingAlkeneAuxiliary.tetraOrderIn? from TetraStereo.Engine.RingAlkeneAuxiliary

/-- A direct kernel check of the generic molecular donor sorter on the 69-atom
graph. Along this arm, 10 is incoming, 15 is the tether, 14 is outgoing and
27 is the donor hydrogen. The axis and the atom coordinates stay fixed. -/
private def firstRawOrder (full : Bool) : Option (List Nat) := do
  let m := molecule 1
  let tree ← RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 0)
  let axis := [(0,1),(1,2),(2,3)]
  let mask := if full then axis else [(0,1),(2,3)]
  let view := RingCoreCopies.project (RingCoreCopies.joins axis) (RingCoreCopies.joins mask) tree
  RingAlkeneAuxiliary.tetraOrderIn? m view { RawMolecule.canonicalRoot 10 5 with history := [5,10,9,8,7,0] }

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem raw_donor_orders :
    firstRawOrder false = some [10,15,14,27] ∧ firstRawOrder true = some [15,10,14,27] := by
  decide +kernel

/-- Measure the first unequal sphere from either physical occurrence of the
shared donor. The occurrence tree and sibling sorting both come from the raw reader. -/
private def donorDifference? (m : RawMolecule) (view : RawMolecule.CanonicalSourceTree)
    (history : List Nat) (incoming tether : Nat) : Option (Nat × Ordering) := do
  let incidences ← RingAlkeneAuxiliary.incidentAt? history none view
  let layers := fun atom => do
    let [t] := incidences.filter (fun t =>
      let n := RingAlkeneAuxiliary.source t
      !n.forcedLeaf && n.atom == atom) | none
    return RingAlkeneLocality.atomicLayers m (2*m.atomCount+3) (RingAlkeneAuxiliary.forwardTree t)
  let a ← layers incoming
  let b ← layers tether
  let compareAt := fun i => RawMolecule.compareSparseCanonicalLayer RawMolecule.compareCIPAtomicLabel
    (a[i]?.getD []) (b[i]?.getD [])
  let i ← (List.range (max a.length b.length)).find? (fun i => compareAt i != .eq)
  return (i,compareAt i)

/-- The same graph generator handles orders larger than the exhaustive regression.
With an argument, replay the baseline, the full choice and every single retained bond. -/
private def check (k : Nat) (exhaustive : Bool) : IO Unit := do
  let m := molecule k
  let g := geometry k m
  let inner := interior k
  let read := RingAlkeneAuxiliary.cumuleneInteriorChoice? m g 0 (far k)
  let tether := TetraStereo.Examples.CumuleneRingFamily.start k 2
  let shared := TetraStereo.Examples.CumuleneRingFamily.donor k
  let test := if exhaustive then inner.sublists else ([[],inner] ++ inner.map (inner.erase ·)).eraseDups
  unless inner.length == k && (RingCoreCopies.auxiliaryChain? m 0 (far k)) == some (axisVertices k) do
    throw (IO.userError s!"order {k}, axis admission")
  let axis := (axisVertices k).zip (axisVertices k).tail
  let some root := RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 0)
    | throw (IO.userError s!"order {k}, occurrence tree")
  for s in test do
    let mask := [axis.head!] ++ s ++ [axis.getLast!]
    let view := RingCoreCopies.project (RingCoreCopies.joins axis) (RingCoreCopies.joins mask) root
    let depth := inner.findIdx (fun e => !s.contains e) + k + 5
    let sign := if s == inner then Ordering.lt else Ordering.gt
    for arm in [0,1] do
      let via := TetraStereo.Examples.CumuleneRingFamily.path k arm
      let result := donorDifference? m view (via ++ [shared]) via.getLast! tether
      unless result == some (depth,sign) do
        throw (IO.userError s!"order {k}, arm {arm}, suppressed {s}, first difference {repr result}")
    let actual := read s
    let structural := Priority.descriptor? (inner.map fun e => !s.contains e)
    unless actual == structural && actual == some (expected k (s == inner)) do
      throw (IO.userError s!"order {k}, suppressed {s}, reading {repr actual}")
  let mirror : TetraStereo.OneCenter.SpatialConfiguration := ⟨g.positions.map (·.reflectX)⟩
  for s in [[],inner] do
    let planar := k%2 == 1
    let mirrored := expected k (if planar then s != inner else s == inner)
    let choice := RingAlkeneAuxiliary.cumuleneInteriorChoice? m
    let original := expected k (s == inner)
    unless choice g (far k) 0 s == some original do
      throw (IO.userError s!"reversed terminals at order {k}")
    unless choice mirror 0 (far k) s == some mirrored && choice mirror (far k) 0 s == some mirrored do
      throw (IO.userError s!"reflection at order {k}")
  IO.println s!"order {k}, {m.atomCount} atoms, {test.length} public readings"
  (← IO.getStdout).flush
end CumuleneRingFamily
assert_kernel_only CumuleneRingFamily.raw_donor_orders

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    for k in [1,2,8] do CumuleneRingFamily.check k true
    for k in [9,12] do CumuleneRingFamily.check k false
  else
    for arg in args do
      let some k := arg.toNat? | throw (IO.userError "expected a positive interior-bond count")
      if k == 0 then throw (IO.userError "expected a positive interior-bond count")
      CumuleneRingFamily.check k false
