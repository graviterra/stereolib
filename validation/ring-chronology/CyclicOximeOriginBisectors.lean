import CyclicOximeClassCensus
import TetraStereo.Engine.RingClosureOriginBisector

namespace CyclicOximeOriginBisectors
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingClosureOriginBisector
open CyclicOximePendantConformers (Sample molecule)
open private source children coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary

private def nodes : Nat → CanonicalSourceTree → List CanonicalBranchNode
  | 0,_ => []
  | d+1,t => source t :: (children t).flatMap (nodes d)

private def pairs (xs : List α) : List (α × α) :=
  xs.flatMap fun x => xs.map (x,·)

private def checkView (s : Sample) (m : RawMolecule) (v : CanonicalSourceTree) (copy : Bool) : IO Unit := do
  let ns := nodes (m.atomCount+3) v
  let actual := ns.filter fun n => n.provenance == .realAtom
  let copies := ns.filter fun n => match n.provenance with
    | .ringDuplicate _ | .multipleBondDuplicate _ => true
    | _ => false
  let some resolved := copies.mapM (represented? v) | throw (IO.userError "unresolved duplicate")
  let origins := (resolved.map (·.history.reverse)).eraseDups
  let qs := pairs origins
  let cuts := qs.map fun (a,b) => cut a b
  let classes := patterns cuts
  let representativesInTree := (representatives cuts).eraseDups
  let score (f : List Nat) := qs.map fun (a,b) =>
    decide (CanonicalComparisonFrame.pathDistance f a < CanonicalComparisonFrame.pathDistance f b)
  let observed := (actual.map fun n => score n.history.reverse).eraseDups
  unless !origins.isEmpty && classes.all observed.contains && observed.all classes.contains &&
      actual.all (fun n => cuts.map (·.wins n.history.reverse) == score n.history.reverse) do
    throw (IO.userError s!"{s.name}: priority pattern mismatch")
  IO.println s!"{s.name} copy={copy}: {copies.length} duplicates, {origins.length} distinct origins, {actual.length} real focuses, {representativesInTree.length} candidate addresses, {classes.length} distinct joint priority patterns."

private def replay (s : Sample) : IO Unit := do
  let m ← molecule s
  let some tree := coreTree? m 0 [(0,4)] | throw (IO.userError s!"{s.name}: missing tree")
  for copy in [false,true] do
    let chosen := if copy then [(0,4)] else []
    checkView s m (RingCoreCopies.project (RingCoreCopies.joins [(0,4)]) (RingCoreCopies.joins chosen) tree) copy

private def junction (s : Sample) (path : List Nat) (rays : Nat × Nat)
    (expected : List (List Nat)) : IO Unit := do
  let m ← molecule s
  let some tree := coreTree? m 0 [(0,4)] | throw (IO.userError "missing imine tree")
  let v := RingCoreCopies.project (RingCoreCopies.joins [(0,4)]) (RingCoreCopies.joins []) tree
  let some c := RingTwoSidedDonors.follow? path.tail ⟨v,none⟩ | throw (IO.userError "missing auxiliary")
  let closure (ray : Nat) := (children c.tree).filter (fun child => (source child).atom == ray)
    |>.flatMap (nodes (m.atomCount+3)) |>.filter fun n => match n.provenance with
      | .ringDuplicate _ => true
      | _ => false
  let [a] := closure rays.1 | throw (IO.userError "first duplicate")
  let [b] := closure rays.2 | throw (IO.userError "second duplicate")
  let some ab := pairCut? v a b | throw (IO.userError "unresolved forward cut")
  let some ba := pairCut? v b a | throw (IO.userError "unresolved reverse cut")
  unless [ab.boundary,ba.boundary] == expected.map some && ab.wins [0] && ba.wins path do
    throw (IO.userError s!"{s.name}: incorrect bisector {repr ab}, {repr ba}")
  let real := (nodes (m.atomCount+3) v).filter fun n => n.provenance == .realAtom
  let mut ties := 0
  for f in real do
    let some x := RingAuxiliaryClosureChoice.distance? .auxiliary v f.history 0 a | throw (IO.userError "distance")
    let some y := RingAuxiliaryClosureChoice.distance? .auxiliary v f.history 0 b | throw (IO.userError "distance")
    unless ab.wins f.history.reverse == decide (x < y) && ba.wins f.history.reverse == decide (y < x) do
      throw (IO.userError "native distance mismatch")
    if x == y then ties := ties+1
  unless (ties > 0) == (s.name == "fused") do throw (IO.userError "tie locus")
  IO.println s!"{s.name}: boundaries {expected}, {ties} equidistant real occurrences among {real.length}."

#eval show IO Unit from do
  let rows ← CyclicOximeClassCensus.samples
  unless rows.length == 6 do throw (IO.userError "missing molecular controls")
  for s in rows do replay s
  let file := "validation/ring-chronology/random-rings/endocyclic-closure/oxime-pendant-conformers.jsonl"
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter (!·.isEmpty)
  let samples : List Sample ← lines.mapM fun line => IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson?)
  let find (name : String) := samples.find? fun s => s.name == name && s.seed == 42
  let some fused := find "fused" | throw (IO.userError "fused")
  let some bridged := find "bridged" | throw (IO.userError "bridged")
  junction fused [0,1,2,6,11,10,9,8,7] (6,10) [[0,1,2,6,11],[0,1,2,6,11,10]]
  junction bridged [0,1,2,6,7,8,9,10] (11,12) [[0,1,2,6,7],[0,1,2,6,7]]
end CyclicOximeOriginBisectors
