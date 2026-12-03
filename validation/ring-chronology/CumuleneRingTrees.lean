import TetraStereo.Examples.CumuleneRingFamily

namespace CumuleneRingTrees
open TetraStereo.OneCenter TetraStereo.Engine TetraStereo.Examples.CumuleneRingFamily
open private RingAlkeneAuxiliary.incidentAt? RingAlkeneAuxiliary.source RingAlkeneAuxiliary.forwardTree
  RingAlkeneAuxiliary.comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private TetraStereo.Examples.CumuleneRingFamily.path TetraStereo.Examples.CumuleneRingFamily.start
  TetraStereo.Examples.CumuleneRingFamily.donor TetraStereo.Examples.CumuleneRingFamily.carbonCount
  from TetraStereo.Examples.CumuleneRingFamily

/-- Parentheses keep the complete branching structure. Sorting only sibling
strings erases written bond order. Every occurrence contributes its own code. -/
private def code (label : Nat → Nat) (t : RingEndocyclicCoreCut.Tree) : String :=
  match t with
  | .node v cs => "(" ++ toString (label v) ++ ":" ++ String.join ((cs.map (code label)).mergeSort) ++ ")"

private def check (k : Nat) (exhaust : Bool) : IO Unit := do
  let m := molecule k
  let some built := RingAlkeneAuxiliary.comparisonRoot? m 0 | throw (IO.userError "general reader refused")
  let some direct := RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 0)
    | throw (IO.userError "occurrence enumeration refused")
  let axis := (axisVertices k).zip (axisVertices k).tail
  let es := interior k
  let masks := if exhaust then es.sublists else ([[],es] ++ es.map (es.erase ·)).eraseDups
  for s in masks do
    let r := Priority.donorRays (es.map fun e => !s.contains e)
    let once := RingCoreCopies.joins ([axis.head!] ++ s ++ [axis.getLast!])
    for t in [built,direct] do
      let root := RingCoreCopies.project (RingCoreCopies.joins axis) once t
      for i in [0,1] do
        let via := TetraStereo.Examples.CumuleneRingFamily.path k i
        let other := TetraStereo.Examples.CumuleneRingFamily.path k (1-i)
        let some cs := RingAlkeneAuxiliary.incidentAt? (via ++ [TetraStereo.Examples.CumuleneRingFamily.donor k]) none root
          | throw (IO.userError "missing real donor occurrence")
        unless cs.length == 4 do throw (IO.userError "unexpected donor degree")
        for (atom,ray) in [(via.getLast!,r.incoming),(other.getLast!,r.outgoing),
            (TetraStereo.Examples.CumuleneRingFamily.start k 2,r.pendant),
            (TetraStereo.Examples.CumuleneRingFamily.carbonCount k+1,.node 1 [])] do
          let [u] := cs.filter (fun u => (RingAlkeneAuxiliary.source u).atom == atom)
            | throw (IO.userError "missing or repeated donor incidence")
          let actual := code m.atomZAt (RingAlkeneAuxiliary.forwardTree u)
          let expected := code id ray
          unless actual == expected do throw (IO.userError s!"order {k}, arm {i}, atom {atom}, mask {repr s}\n{actual}\n{expected}")
  IO.println s!"order {k}, {masks.length} masks, both builders, all eight complete donor rays"
end CumuleneRingTrees

def main : IO Unit := do
  for k in List.range 9 do CumuleneRingTrees.check k true
  for k in [9,15] do CumuleneRingTrees.check k false
