import CyclicOximeClassCensus
import TetraStereo.Engine.RingOximeClosureCompile

namespace CyclicOximeMethylJunctions
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open CyclicOximePendantConformers (Sample molecule)
open private points labels from CyclicOximePendantConformers

#eval show IO Unit from do
  let file := "validation/ring-chronology/random-rings/endocyclic-closure/oxime-methyl-junctions.jsonl"
  let rows := ((← IO.FS.readFile file).splitOn "\n").filter (!·.isEmpty)
  let samples : List Sample ← rows.mapM fun row => IO.ofExcept (Lean.Json.parse row >>= Lean.fromJson?)
  let expected := ["chords-Me7","chords-Me8","chords-Me9","bridges-Me7","bridges-Me8","bridges-Me9","bridges-Me12"]
  unless samples.map (·.name) == expected do throw (IO.userError "methyl series incomplete")
  for s in samples do
    let m ← molecule s
    let ps ← points s
    let some read := RingOximeClosureCompile.prepare? m 0 4 | throw (IO.userError s.name)
    let a := read ⟨ps⟩
    let b := read ⟨ps.map CartesianPoint3.reflectX⟩
    unless a.map (·.center) == some 2 && b.map (·.center) == some 2 &&
        labels a == s.original && labels b == s.mirror do
      throw (IO.userError s!"{s.name}: Lean {labels a}/{labels b}, RDKit {s.original}/{s.mirror}")
    IO.println s!"{s.name}: {labels a} / {labels b}"
end CyclicOximeMethylJunctions
