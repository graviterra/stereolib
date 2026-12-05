import CyclicOximeClassCensus
import TetraStereo.Engine.RingOximeClosureCompile

namespace CyclicOximePreparedPoses
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open CyclicOximePendantConformers (Sample molecule)
open private points labels from CyclicOximePendantConformers

#eval show IO Unit from do
  let file := "validation/ring-chronology/random-rings/endocyclic-closure/oxime-compiled-conformers.jsonl"
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter (!·.isEmpty)
  let rows : List Sample ← lines.mapM fun row => IO.ofExcept (Lean.Json.parse row >>= Lean.fromJson?)
  let baseline ← CyclicOximeClassCensus.samples
  unless rows.map (·.name) == ["two-fused","fused-bridged"] do throw (IO.userError "wrong alternate poses")
  for s in rows do
    let some original := baseline.find? (·.name == s.name) | throw (IO.userError s.name)
    unless s.atoms == original.atoms && s.bonds == original.bonds && s.points != original.points &&
        s.original != original.original do throw (IO.userError "alternate pose is not a changed report on the same graph")
    let m ← molecule original
    let some read := RingOximeClosureCompile.prepare? m 4 0 | throw (IO.userError "graph preparation")
    unless (read ⟨[]⟩).isNone do throw (IO.userError "accepted a missing coordinate table")
    for pose in [original,s] do
      let ps ← points pose
      let a := read ⟨ps⟩
      let b := read ⟨ps.map CartesianPoint3.reflectX⟩
      unless a.map (·.center) == some 2 && b.map (·.center) == some 2 &&
          labels a == pose.original && labels b == pose.mirror do
        throw (IO.userError s!"{s.name}, seed {pose.seed}: Lean {labels a}/{labels b}, RDKit {pose.original}/{pose.mirror}")
      IO.println s!"{s.name} seed {pose.seed}: {labels a} / {labels b}"
end CyclicOximePreparedPoses
