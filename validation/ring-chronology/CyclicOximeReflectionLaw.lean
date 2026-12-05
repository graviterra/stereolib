import CyclicOximeClassCensus
import TetraStereo.Engine.RingOximeClosureReflection

namespace CyclicOximeReflectionLaw
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open CyclicOximePendantConformers (molecule)
open private points labels from CyclicOximePendantConformers
open RingOximeClosureReflection (mirrorPair? reflected)

#eval show IO Unit from do
  let selected := (← CyclicOximeClassCensus.samples).filter fun s =>
    s.name == "two-chords" || s.name == "two-bridges"
  unless selected.map (·.name) == ["two-chords","two-bridges"] do throw (IO.userError "missing fixtures")
  for s in selected do
    let m ← molecule s
    let ps ← points s
    let cfg : SpatialConfiguration := ⟨ps⟩
    let some read := RingOximeClosureCompile.prepare? m 4 0 | throw (IO.userError s!"{s.name}: preparation")
    let some (a,b) := mirrorPair? read cfg | throw (IO.userError s!"{s.name}: missing report")
    unless labels (some a) == s.original && labels (some b) == s.mirror && a.center == 2 &&
        b.center == 2 && read (reflected cfg) == some b do throw (IO.userError s!"{s.name}: mirror mismatch")
    let planar : SpatialConfiguration := ⟨ps.map fun p => {p with x := 0}⟩
    unless (read planar).isNone && (mirrorPair? read ⟨[]⟩).isNone do throw (IO.userError s!"{s.name}: degenerate input")
    IO.println s!"{s.name}: {s.original} / {s.mirror}; planar and empty coordinate tables refused."
end CyclicOximeReflectionLaw
