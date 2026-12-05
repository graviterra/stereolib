import CyclicOximeJunctionFamily
import TetraStereo.Engine.RingOximeClosureOrbits

namespace CyclicOximeClosureOrbits
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingOximeClosureOrbits
open private coreTree? source children from TetraStereo.Engine.RingAlkeneAuxiliary
open private variantSites from CyclicOximeJunctionFamily
open private points labels from CyclicOximePendantConformers
open private rotate from CyclicOximeCouplingReplay
open CyclicOximePendantConformers (Sample molecule)

private def involution (pairs : List (Nat × Nat)) (i : Nat) : Nat :=
  (pairs.findSome? fun (a,b) => if a == i then some b else if b == i then some a else none).getD i

private def generators : List (Nat → Nat) :=
  [involution [(1,3),(12,15),(13,16)],involution [(7,11),(19,24)],involution [(8,10),(20,23)]]

#eval show IO Unit from do
  let file := "validation/ring-chronology/random-rings/endocyclic-closure/oxime-multijunction.jsonl"
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter (!·.isEmpty)
  let samples : List Sample ← lines.mapM fun line => IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson?)
  let some s := samples.find? (·.name == "two-chords") | throw (IO.userError "missing graph")
  let m ← molecule s
  let ps ← points s
  let anchor := [0,1,2,6,7,8,9,10,11]
  let paths := reachable generators anchor 3
  let some tree := coreTree? m 0 [(0,4)] | throw (IO.userError "source tree")
  for copies in [[],[(0,4)]] do
    let v := RingCoreCopies.project (RingCoreCopies.joins [(0,4)]) (RingCoreCopies.joins copies) tree
    let mut rows := []
    for ray in [1,3] do
      let [arm] := (children v).filter fun t => (source t).atom == ray | throw (IO.userError "arm")
      rows := rows ++ variantSites m v (m.atomCount+2) arm
    unless paths.length == 8 && decide (paths.Perm (rows.map Prod.fst)) do throw (IO.userError "orbit coverage")
    for f in generators do
      unless preserves m 0 4 1 3 f && rows.all (fun (p,a,b) =>
        rows.contains (p.map f,a.map f,b.map f)) do throw (IO.userError "frame transport")
    IO.println s!"{copies.length} imine copies: three graph involutions transport all eight addresses and both orders."
  let first := configuration? m ⟨ps⟩ 0 4 generators anchor 3
  let reflected := configuration? m ⟨ps.map CartesianPoint3.reflectX⟩ 4 0 generators anchor 3
  unless labels first == s.original && labels reflected == s.mirror &&
      first.map (·.center) == some 2 && reflected.map (·.center) == some 2 do
    throw (IO.userError s!"unexpected joint reports {labels first}/{labels reflected}")
  let bad := involution [(7,11)]
  unless (configuration? m ⟨ps⟩ 0 4 [bad] anchor 3).isNone &&
      (configuration? m ⟨ps⟩ 0 4 generators anchor 2).isNone do throw (IO.userError "invalid witness accepted")
  let cut := 7
  let move := fun j => (j + m.atomCount - cut) % m.atomCount
  let undo := fun j => (j + cut) % m.atomCount
  let transported := generators.map fun f j => move (f (undo j))
  let reordered := configuration? (rotate m cut) ⟨ps.drop cut ++ ps.take cut⟩
    (move 4) (move 0) transported (anchor.map move) 3
  unless reordered.map (·.center) == some (move 2) && labels reordered == s.original do
    throw (IO.userError "configuration changed under renumbering")
  let auto := automatic? m ⟨ps⟩ 0 4
  let autoMirror := automatic? m ⟨ps.map CartesianPoint3.reflectX⟩ 4 0
  let autoRotated := automatic? (rotate m cut) ⟨ps.drop cut ++ ps.take cut⟩ (move 4) (move 0)
  unless auto == first && autoMirror == reflected && autoRotated == reordered do
    throw (IO.userError "automatic discovery disagrees with the explicit molecular certificate")
  IO.println s!"Automatically found {(exchanges m 0 4 1 3).length} exchanges from the atom and bond records."
  IO.println s!"Original {labels first}, mirror {labels reflected}, renumbered {labels reordered}."
  IO.println "Rejected the incomplete orbit and the exchange that leaves attached hydrogens behind."
end CyclicOximeClosureOrbits
