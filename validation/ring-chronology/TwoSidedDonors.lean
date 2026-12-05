import TetraStereo.Engine.RingTwoSidedDonors

/-! The construction root is one CHDCl carbon. Its ray is tied with
the other CHDCl ray at the central carbon bearing F and cyclopropyl. -/
namespace TwoSidedDonorsReplay
open TetraStereo.OneCenter TetraStereo.Engine RingTwoSidedDonors
open private RingAlkeneAuxiliary.coreTree? RingAlkeneAuxiliary.saturatedSite?
  from TetraStereo.Engine.RingAlkeneAuxiliary

def molecule : RawMolecule where
  atoms := ([.C,.F,.C,.C,.C,.C,.C,.Cl,.H,.H,.Cl,.H,.H,.H,.H,.H,.H,.H] : List Element).zipIdx.map
    fun (e,i) => {AtomSpec.aliphatic e with isotope? := if i == 9 || i == 12 then some 2 else none}
  bonds := ([(0,1),(0,2),(0,5),(0,6),(2,3),(3,4),(4,2),(5,7),(5,8),(5,9),
    (6,10),(6,11),(6,12),(2,13),(3,14),(3,15),(4,16),(4,17)] : List (Nat × Nat)).map
    fun (a,b) => ⟨a,b,.single⟩

/-- Points on the moment curve give a nonzero determinant for every four
distinct indices. A transposition at one site leaves the other frames fixed. -/
def geometry (center left right : Bool) : SpatialConfiguration :=
  let swap (x a b : Nat) := if x == a then b else if x == b then a else x
  ⟨(List.range molecule.atomCount).map fun i =>
    let i := if center then swap i 1 2 else i
    let i := if left then swap i 8 9 else i
    let t : ℚ := if right then swap i 11 12 else i
    ⟨t,t*t/4,t*t*t/16⟩⟩

private def old? (root : Nat) := do
  let t ← RingAlkeneAuxiliary.coreTree? molecule root []
  let c ← follow? [0] ⟨t,none⟩
  RingAlkeneAuxiliary.saturatedSite? molecule root t c.tree

private def test (root : Nat) : IO Unit := do
  unless (old? root).isNone do throw (IO.userError "expected child-only refusal")
  let some plan := plan? molecule root [0] | throw (IO.userError "two-sided compilation failed")
  unless (plan.arms.filterMap id).length == 2 do throw (IO.userError "expected two compiled rays")
  unless (plan.arms.head?.join).isSome do throw (IO.userError "incoming component missing")
  for center in [false,true] do
    for left in [false,true] do
      for right in [false,true] do
        let g := geometry center left right
        let read := LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?)
        let some l := read [7,0,9,8] | throw (IO.userError "left hand")
        let some r := read [10,0,12,11] | throw (IO.userError "right hand")
        let some h := read (if l == .R then [1,5,6,2] else [1,6,5,2]) | throw (IO.userError "center hand")
        let letter := pseudoRSOfRS h
        let expected : Option RingNestedActivePair.Labels :=
          if l == r then none else some (.pseudoasymmetric letter,.pseudoasymmetric letter)
        unless plan.labels? read == some expected do throw (IO.userError s!"mismatch at {root} {center} {left} {right}")
        unless fromRaw? molecule g root [0] == some expected do throw (IO.userError "raw reader disagrees")
        let hand (v : RS) := if v == .R then "R" else "S"
        let result := if l == r then "" else if letter == .r then "r" else "s"
        IO.println s!"root {root} ROW {center.toNat}{left.toNat}{right.toNat} [{result}] {hand l} {hand r}"
  unless (plan.labels? (fun _ => none)).isNone do throw (IO.userError "read missing geometry")

end TwoSidedDonorsReplay

def main : IO Unit := do
  TwoSidedDonorsReplay.test 5
  TwoSidedDonorsReplay.test 6
