import CyclicOximePendantConformers
import TetraStereo.Engine.RingOximeClosureExact

namespace CyclicOximeClosureCensus
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary RingOximeClosureChoices
open CyclicOximePendantConformers (Sample molecule)
open private coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary

#eval show IO Unit from do
  let path := "validation/ring-chronology/random-rings/endocyclic-closure/oxime-multijunction.jsonl"
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty)
  let cases := [("two-fused",5),("fused-bridged",5),("two-chords",4),("two-bridges",4),("fused-and-bridge",5),("two-cycles",2)]
  unless lines.length == cases.length do throw (IO.userError "row count")
  for (line,(name,k)) in lines.zip cases do
    let s : Sample ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson?)
    unless s.name == name do throw (IO.userError s!"expected {name}")
    let m ← molecule s
    let some tree := coreTree? m 0 [(0,4)] | throw (IO.userError "missing source tree")
    for copies in [[],[(0,4)]] do
      let v := RingCoreCopies.project (RingCoreCopies.joins [(0,4)]) (RingCoreCopies.joins copies) tree
      for ray in [1,3] do
        let some a := arm? m 0 ray v .construction | throw (IO.userError s!"{name}: construction")
        let some b := arm? m 0 ray v .auxiliary | throw (IO.userError s!"{name}: auxiliary")
        unless RingOximeClosureExact.differences a b == some k && (variants a b).length == 2^k do
          throw (IO.userError s!"{name}: unexpected differences in arm {ray}")
    IO.println s!"{name}: {k} disagreements on each arm, {2^k} x {2^k} orders in each imine-copy projection"
end CyclicOximeClosureCensus
