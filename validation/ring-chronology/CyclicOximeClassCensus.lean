import CyclicOximeClosureOrbits
import TetraStereo.Engine.RingOximeClosureClasses
namespace CyclicOximeClassCensus
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingOximeClosureClasses
open CyclicOximePendantConformers (Sample molecule)

def samples : IO (List Sample) := do
  let file := "validation/ring-chronology/random-rings/endocyclic-closure/oxime-multijunction.jsonl"
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter (!·.isEmpty)
  lines.mapM fun line => IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson?)

#eval show IO Unit from do
  let gens : List (Nat → Nat) := [Equiv.swap 0 1,Equiv.swap 1 2]
  let bs := classes 4 gens [[0],[2],[3]]
  unless ((bs.map List.length).mergeSort == [1,3]) && bs.flatten.contains [1] &&
      bs.all (closed gens) && (policies bs).length == 4 do throw (IO.userError "missing intermediate path")
  IO.println "Two observed addresses are connected through an unobserved address; a fourth address is independent."
  let expected := [("two-fused",[2,2,2,2,2]),("fused-bridged",[2,2,2,2,2]),
    ("two-chords",[8]),("two-bridges",[4,4]),("fused-and-bridge",[2,2,2,2,2]),("two-cycles",[2,2])]
  let rows ← samples
  unless rows.length == expected.length do throw (IO.userError "sample count")
  for (s,(name,sizes)) in rows.zip expected do
    let m ← molecule s
    let some p := prepare? m 0 4 1 3 | throw (IO.userError s!"{s.name}: no checked partition")
    let actual := (p.blocks.map List.length).mergeSort
    unless s.name == name && actual == sizes && decide p.blocks.flatten.Nodup do
      throw (IO.userError s!"{s.name}: unexpected orbit partition {actual}")
    IO.println s!"{s.name}: {p.generators.length} graph exchanges, classes {actual}, {(policies p.blocks).length} metric policies."
end CyclicOximeClassCensus
