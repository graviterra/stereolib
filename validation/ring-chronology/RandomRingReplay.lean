import TetraStereo.Engine.RingMonoalkeneReport
import TetraStereo.Engine.RingSparseFoldedReport

/-! Replay the exact rounded coordinates and graphs from random_ring_screen.py.
The saturated evaluator is proved equal to the raw public API by raw_exact. -/
open TetraStereo.OneCenter TetraStereo.Engine

namespace RandomRingReplay

structure Sample where
  name : String
  atoms : List String
  bonds : List (List Nat)
  points : List (List Int)
  roots : List Nat
  deriving Lean.FromJson

private def atom (s : String) : Except String AtomSpec := do
  let e ← match s with
    | "C" => pure Element.C
    | "H" => pure Element.H
    | "F" => pure Element.F
    | "O" => pure Element.O
    | _ => throw s!"unsupported element {s}"
  return .aliphatic e

private def label : LocalizedTetrahedralRSPseudoDescriptor → String
  | .chiral .R => "R"
  | .chiral .S => "S"
  | .pseudoasymmetric .r => "r"
  | .pseudoasymmetric .s => "s"

private def bondLabel (m : RawMolecule) (g : SpatialConfiguration) : IO String :=
  match RingMonoalkeneReport.Exocyclic.bond? m g with
  | some (.alkene .E) => pure "E"
  | some (.alkene .Z) => pure "Z"
  | some (.enantiomorphicDoubleBond .seqCis) => pure "z"
  | some (.enantiomorphicDoubleBond .seqTrans) => pure "e"
  | some (.refused .notStereogenic) => pure "-"
  | none => pure "?"
  | _ => throw (IO.userError "unexpected bond outcome")

def replay (s : Sample) : IO Unit := do
  let atoms ← IO.ofExcept (s.atoms.mapM atom)
  let bonds ← s.bonds.mapM fun edge => do
    let [a,b,k] := edge | throw (IO.userError "expected two endpoints and an order")
    unless k == 1 || k == 2 do throw (IO.userError "bad bond order")
    pure (⟨a,b,if k == 1 then .single else .double⟩ : RawBond)
  let m : RawMolecule := {atoms,bonds}
  let points ← s.points.mapM fun point => do
    let [x,y,z] := point | throw (IO.userError "expected three coordinates")
    pure (⟨(x : ℚ)/10000,(y : ℚ)/10000,(z : ℚ)/10000⟩ : CartesianPoint3)
  let g : SpatialConfiguration := ⟨points⟩
  let reflected : SpatialConfiguration := ⟨points.map CartesianPoint3.reflectX⟩
  unless m.stereochemicalAdmissible? && g.positions.length == m.atomCount do
    throw (IO.userError s!"malformed case {s.name}")
  let run := if bonds.any (fun b => b.kind == .double) then RingMonoalkeneReport.combined?
    else RingSparseFoldedReport.fromRaw?
  let out ← IO.getStdout
  let readAtom (positions : SpatialConfiguration) (root : Nat) : IO (String × String) :=
    match run m positions [root] with
      | some [(id,h)] => do
        unless id == root do throw (IO.userError "unexpected atom")
        pure (h.map (label ∘ Prod.fst) |>.getD "-", h.map (label ∘ Prod.snd) |>.getD "-")
      | none => pure ("?","?")
      | _ => throw (IO.userError "unexpected public row")
  for root in s.roots do
    let (x,y) ← readAtom g root
    let (y',x') ← readAtom reflected root
    unless x == x' && y == y' do
      throw (IO.userError s!"{s.name} atom {root} disagrees with its explicit reflection: {x}/{y}, {y'}/{x'}")
    out.putStrLn s!"{s.name} {root} {x} {y}"
  if bonds.any (fun b => b.kind == .double) then
    let original ← bondLabel m g
    let reflectedBond ← bondLabel m reflected
    out.putStrLn s!"{s.name} bond {original} {reflectedBond}"
  out.flush

end RandomRingReplay

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a JSONL corpus path")
  for line in (← IO.FS.readFile path).splitOn "\n" do
    unless line.isEmpty do
      let parsed ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson?)
      RandomRingReplay.replay parsed
