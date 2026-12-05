import CyclicOximeClosureOrbits
import TetraStereo.Engine.RingOximeClosureClasses

namespace CyclicOximeClassReports
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingOximeClosureClasses
open private points labels from CyclicOximePendantConformers
open private rotate from CyclicOximeCouplingReplay
open CyclicOximePendantConformers (Sample molecule)

private def check (s : Sample) : IO Unit := do
  let m ← molecule s
  let ps ← points s
  let g := fun j => ps[j]?
  let first := configuration? m ⟨ps⟩ 0 4
  let mirror := configuration? m ⟨ps.map CartesianPoint3.reflectX⟩ 4 0
  unless first.map (·.center) == some 2 && mirror.map (·.center) == some 2 &&
      labels first == s.original && labels mirror == s.mirror do
    throw (IO.userError s!"{s.name}: reports {labels first}/{labels mirror}")
  IO.println s!"{s.name}: original {labels first}, mirror {labels mirror}."
  if s.name != "two-bridges" then return
  let cut := 7
  let move := fun j => (j + m.atomCount - cut) % m.atomCount
  let rotated := configuration? (rotate m cut) ⟨ps.drop cut ++ ps.take cut⟩ (move 4) (move 0)
  unless labels rotated == s.original && rotated.map (·.center) == some (move 2) do
    throw (IO.userError "renumbered two-bridge report")
  let exchanges := graphExchanges m 0 4 1 3
  unless exchanges.any (fun f => f 1 == 1 && f 7 == 11 && f 8 == 10 && f 12 == 13) do
    throw (IO.userError "coordinated bridge exchange missing")
  let some old := prepareWith? m 0 4 1 3 (RingOximeClosureOrbits.exchanges m 0 4 1 3)
    | throw (IO.userError "incomplete subgroup")
  let read := RingOximeClosureOrbits.readRaw? m 0 4 1 3 g
  unless old.blocks.map List.length == [2,2,2,2] && (consensus? old.blocks read).isNone do
    throw (IO.userError "single-pair generator control")
  let some part := prepare? m 0 4 1 3 | throw (IO.userError "bridge partition")
  let native := (policies part.blocks).map fun pol => read (RingOximeClosureOrbits.restrictPolicy part.blocks.flatten pol)
  let expected : RingRetainedStereoDecision.Result := ⟨some .likePair,1⟩
  unless native == List.replicate 4 (some (expected,expected)) do throw (IO.userError "four policy readings")
  IO.println "Two-bridge control: four classes refuse; the coordinated exchange gives two classes and Rule 4b +1/+1 on all four policies."
  IO.println s!"Renumbered two-bridge report {labels rotated}."

#eval show IO Unit from do
  let file := "validation/ring-chronology/random-rings/endocyclic-closure/oxime-multijunction.jsonl"
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter (!·.isEmpty)
  let samples : List Sample ← lines.mapM fun row => IO.ofExcept (Lean.Json.parse row >>= Lean.fromJson?)
  for name in ["two-bridges","two-cycles"] do
    let some s := samples.find? (·.name == name) | throw (IO.userError name)
    check s
end CyclicOximeClassReports
