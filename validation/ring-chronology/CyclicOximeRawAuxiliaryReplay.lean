import CyclicOximeBondPrediction
import CyclicOximeCouplingReplay

namespace CyclicOximeRawAuxiliaryReplay
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingAlkeneAuxiliary
open CyclicOximeRawAuxiliaryReader CyclicOximeSparseStem CyclicOximeAuxiliaryRanks
open private raw forked from CyclicOximePair
open private nested rotate from CyclicOximeCouplingReplay

/-- Attach a saturated second ring of the specified size after t methylenes. -/
private def secondRing (r t cycle : Nat) :=
  let m := raw r (t+cycle) true
  {m with bonds := ⟨r+2+t,r+1+t+cycle,.single⟩ :: m.bonds}

private def check (r t cut : Nat) (tip : Tip) (sample : RawMolecule) : IO Unit := do
  let base := sample.withExplicitHydrogens
  let m := rotate base cut
  let move := fun a => (a+base.atomCount-cut%base.atomCount)%base.atomCount
  let i := move 0
  let n := move r
  let mid := r/2
  let k := mid-1
  let some h := (m.writtenNeighbors (move mid)).find? (fun u => m.atomZAt u == 1) | throw (IO.userError "missing H")
  let some pred := CyclicOximeBondPrediction.predict? m i n | throw (IO.userError s!"no bond prediction r={r}, t={t}")
  unless pred.val == ⟨t,k,tip⟩ do throw (IO.userError "incorrect descriptor threshold")
  let actual := RingCyclicOxime.rawCoupling? m i n
  unless actual == some ⟨decide (t<k),decide (t<k)⟩ do throw (IO.userError "assigned coupling disagrees")
  let mut near : List Nat := []
  for rev in [false,true] do
    let some w := fromBonds? m i n rev | throw (IO.userError "no raw order")
    let s := w.val
    near := s.a :: near
    let up := s.a == move 1
    let a := move (if up then mid-1 else mid+1)
    let b := move (if up then mid+1 else mid-1)
    let path := (List.range mid).map (fun j => move (if up then j+1 else r-(j+1)))
    let expected := ranked tip t k (move (r+2)) a b h
    unless s.path == path && s.order == expected &&
        invariantDonorOrder? m i path [(i,n)] == some expected do
      throw (IO.userError "direct public rank or physical route disagrees")
    unless (order? m {s with tipChildren := s.tipChildren.drop 1}).isNone do
      throw (IO.userError "accepted an incomplete terminal bond inventory")
  unless decide (near.Perm [move 1,move (r-1)]) do throw (IO.userError "traversals cover the same arm")

#eval show IO Unit from do
  let mut seed := 257
  let mut acyclic := 0
  let mut cyclic := 0
  for r in [4,6,8,10,12,14,16] do
    let k := r/2-1
    for t in [k-1,k,k+1] do
      for (mol,tip) in [(raw r (t+1) true,Tip.methyl),(forked r (t+1) 2,.methine),(nested r t 2 3,.quaternary)] do
        seed := (1664525*seed+1013904223)%4294967296
        check r t seed tip mol
        acyclic := acyclic+1
      for cycle in [3,6] do
        seed := (1664525*seed+1013904223)%4294967296
        check r t seed .methine (secondRing r t cycle)
        cyclic := cyclic+1
  IO.println s!"{acyclic} acyclic pendants matched the public descriptor coupling. {cyclic} cyclopropyl or cyclohexyl pendants matched the public descriptor coupling and both strict auxiliary orders. Across all {acyclic+cyclic} graphs, {2*(acyclic+cyclic)} bond-derived orders matched direct evaluation and all incomplete tip inventories were rejected."

end CyclicOximeRawAuxiliaryReplay
