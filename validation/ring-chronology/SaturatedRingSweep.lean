import SpiroRingSizes
import AlkylCutRecognition

/-! Replay both directions of an intact saturated ring, with a fluorine
substituent, a bicyclic substituent, or a second ring at the same root. -/
namespace SaturatedRingSweep
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand OpeningPriorityCertificate
open private selected? from AlkylCutRecognition

inductive Background where | fluoro | cage | spiro deriving DecidableEq

private def bond (a b : Nat) : RawBond := ⟨a,b,.single⟩

private def raw (r l : Nat) (env : Background) : RawMolecule := Id.run do
  let extra := r+l
  let stem := (List.range (r-1)).map (fun i => bond i (i+1)) ++ [bond (r-1) 0,bond 0 r] ++
    (List.range' r (l-1)).map (fun i => bond i (i+1))
  let carbons := List.replicate extra (AtomSpec.aliphatic .C)
  match env with
  | .fluoro => return {atoms := carbons ++ [.aliphatic .F], bonds := stem ++ [bond 0 extra]}
  | .spiro => return {atoms := carbons, bonds := stem ++ [bond (extra-1) 0]}
  | .cage =>
    let edges := [(0,1),(1,2),(0,3),(3,4),(4,2),(0,5),(5,6),(6,2)]
    return {
      atoms := carbons ++ List.replicate 7 (.aliphatic .C)
      bonds := stem ++ [bond 0 extra] ++ edges.map (fun (a,b) => bond (extra+a) (extra+b))}

private def word : Ordering → String | .lt => "lt" | .gt => "gt" | .eq => "eq"

private def check (ring chain : Table) (horizon : Nat) (sign : Ordering) : IO String := do
  for spheres in [1:horizon+2] do
    let actual := compareTable (ring.take spheres) (chain.take spheres)
    let expected := if spheres ≤ horizon then .eq else sign
    unless actual == expected do
      throw (IO.userError s!"Sphere {spheres}, expected {word expected}, observed {word actual}")
  let result := compareTable ring chain
  unless result == sign do throw (IO.userError "Unexpected full-depth order")
  return word result

private def replay (r l : Nat) (env : Background) : IO Unit := do
  let m := (raw r l env).withExplicitHydrogens
  unless m.admissible? do throw (IO.userError "Malformed control")
  let some t := RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 0)
    | throw (IO.userError "Missing production tree")
  let key (a : Nat) : IO Table := do
    let some u := selected? t a | throw (IO.userError s!"Missing unique root neighbour {a}")
    return nuclear m (2*m.atomCount+3) u
  let left ← key 1
  let right ← key (r-1)
  let (label,other,horizon,sign) := match env with
    | .spiro => ("spiro",[r,r+l-1],min r (l+1),compare r (l+1))
    | .cage => ("cage",[r],min r l,if l < r then .gt else .lt)
    | .fluoro => ("F",[r],min r l,if l < r then .gt else .lt)
  for a in other do
    let rival ← key a
    let x ← check left rival horizon sign
    let y ← check right rival horizon sign
    IO.println s!"{r}\t{l}\t{label}\t{a}\t{x}\t{y}"

#eval show IO Unit from do
  for r in [3:13] do
    for l in [1:15] do
      replay r l .fluoro
      replay r l .cage
      if l ≥ 2 then replay r l .spiro

end SaturatedRingSweep
