import CyclicOximeClassCensus
import TetraStereo.Engine.RingOximeClosureCompile

namespace CyclicOximeCompiledPanel
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open CyclicOximePendantConformers (Sample molecule)
open private points labels from CyclicOximePendantConformers
open private rotate from CyclicOximeCouplingReplay

private def replay (s : Sample) : IO Unit := do
  let m ← molecule s
  let ps ← points s
  let some read := RingOximeClosureCompile.prepare? m 4 0 | throw (IO.userError s!"{s.name}: graph preparation")
  let original := read ⟨ps⟩
  let reflected := read ⟨ps.map CartesianPoint3.reflectX⟩
  unless original.map (·.center) == some 2 && reflected.map (·.center) == some 2 &&
      labels original == s.original && labels reflected == s.mirror do
    throw (IO.userError s!"{s.name}: Lean {labels original}/{labels reflected}; RDKit {s.original}/{s.mirror}")
  IO.println s!"{s.name}: {labels original} / {labels reflected}"
  if s.name == "fused-bridged" then
    let cut := 7
    let move := fun j => (j + m.atomCount - cut) % m.atomCount
    let reordered := RingOximeClosureCompile.configuration? (rotate m cut) ⟨ps.drop cut ++ ps.take cut⟩
      (move 4) (move 0)
    unless reordered.map (·.center) == some (move 2) && labels reordered == s.original do
      throw (IO.userError "renumbered fused-bridged joint report")
    IO.println s!"Renumbered fused-bridged: {labels reordered}"

#eval show IO Unit from do
  let samples ← CyclicOximeClassCensus.samples
  unless samples.length == 6 do throw (IO.userError "expected six constitutions")
  for s in samples do replay s
end CyclicOximeCompiledPanel
