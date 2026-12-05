import TetraStereo.Engine.RingRelativeTrees

namespace RelativeTreeReplay
open TetraStereo.OneCenter TetraStereo.Engine RingRelativeTrees

private structure Site where
  atom : Nat
  rays : List Nat
  deriving Lean.FromJson

private structure Request where
  mask : Nat
  groups : List Nat
  allowed : List String
  deriving Lean.FromJson

private structure Record where
  family : String
  atoms : List String
  bonds : List (List Nat)
  p : Nat
  q : Nat
  cis : Bool
  sites : List Site
  requests : List Request
  deriving Lean.FromJson

private def symbol : Option (Option StereoOutcome) → String
  | none => "unavailable"
  | some none => "-"
  | some (some (.alkene .E)) => "E"
  | some (some (.alkene .Z)) => "Z"
  | some (some (.enantiomorphicDoubleBond .seqCis)) => "z"
  | some (some (.enantiomorphicDoubleBond .seqTrans)) => "e"
  | some (some other) => reprStr other

private def constraints (sites : List Site) (req : Request) := Id.run do
  let mut seen : List (Nat × ((Key × Bool) × Bool)) := [(0,((none,false),false))]
  let mut es : List (RingRelativeDonor.Relation Key) := []
  for ((s,group),i) in (sites.zip req.groups).zipIdx do
    let pos := signedKey s.rays
    let hand := req.mask.testBit i
    match seen.lookup group with
    | none => seen := (group,(pos,hand)) :: seen
    | some (other,relative) => es := observe pos other (hand != relative) :: es
  return es

private def kind : RingAlkeneDonors.End → String
  | .ranked => "ranked"
  | .hands .. => "hands"
  | .ordered .. => "ordered"
  | .donors .. => "tree"

private def runRecord (r : Record) : IO Nat := do
  let m : RawMolecule := {
    atoms := r.atoms.map fun a => .aliphatic (if a == "C" then .C else .H)
    bonds := r.bonds.map fun b => ⟨b[0]!,b[1]!,if b[2]! == 2 then .double else .single⟩ }
  let [f] := RingAlkeneAuxiliary.frames m | throw (IO.userError "expected one C=C")
  unless f.p == r.p && f.q == r.q do throw (IO.userError "wrong physical reference order")
  unless r.sites.all (fun s => (s.rays == m.writtenNeighbors s.atom) && s.rays.length == 4 && s.rays.Nodup) do
    throw (IO.userError "invalid donor incidences")
  let some p := prepare? m [(f,some r.cis)] r.p r.q | throw (IO.userError s!"unsupported {r.family}")
  let supplied := r.sites.map (fun s => (signedKey s.rays).1)
  unless p.support.all (fun c => supplied.contains (some c)) do throw (IO.userError "missing donor quartet")
  if r.family != "endo" && !([kind p.left,kind p.right].contains "tree") then
    throw (IO.userError "did not execute nested comparison")
  for req in r.requests do
    unless r.sites.length == req.groups.length do throw (IO.userError "group length mismatch")
    let es := constraints r.sites req
    let labels := (p.outcomes es).map symbol
    unless labels.Perm req.allowed do
      throw (IO.userError s!"{r.family} mask {req.mask} groups {req.groups}: {labels} vs {req.allowed}")
  let impossible := observe (none,false) (none,false) true
  unless (p.outcomes [impossible]).isEmpty do throw (IO.userError "inconsistent group specifications admitted")
  IO.println s!"{r.family}: {r.requests.length} outcome sets, {kind p.left}/{kind p.right}, {p.support.length} distinct physical frames"
  return r.requests.length

private def checkRemainingPlans : IO Unit := do
  let simple := RawMolecule.withExplicitHydrogens {
    atoms := List.replicate 4 (.aliphatic .C)
    bonds := [⟨0,1,.double⟩,⟨0,2,.single⟩,⟨1,3,.single⟩] }
  let path (start : Nat) := Id.run do
    let atoms := 0 :: List.range' start 5 ++ [2]
    return (atoms.zip atoms.tail).map (fun (a,b) => RawBond.mk a b .single)
  let shared := RawMolecule.withExplicitHydrogens {
    atoms := List.replicate 13 (.aliphatic .C)
    bonds := [⟨0,1,.double⟩,⟨1,2,.single⟩] ++ path 3 ++ path 8 }
  let [f] := RingAlkeneAuxiliary.frames simple | throw (IO.userError "butene frame")
  let [b] := RingAlkeneAuxiliary.frames shared | throw (IO.userError "bridge frame")
  for c in [false,true] do
    let some (.ordinary ez) := RingAlkeneAuxiliary.bondPlan? simple [(f,some c)] 0 1
      | throw (IO.userError "expected ordinary plan")
    let some labels := fromSpecification? simple [(f,some c)] 0 1 [] | throw (IO.userError "ordinary reading")
    unless labels.map symbol == [if ez == .Z then "Z" else "E"] do throw (IO.userError "ordinary result")
    let some (.shared frame) := RingAlkeneAuxiliary.bondPlan? shared [(b,some c)] 0 1
      | throw (IO.userError "expected shared bridge plan")
    let some free := fromSpecification? shared [(b,some c)] 0 1 [] | throw (IO.userError "shared reading")
    unless (free.map symbol).Perm ["e","z"] do throw (IO.userError "unanchored bridge hand")
    let edge := observe (signedKey frame.firstOrder) (none,false) true
    let some pinned := fromSpecification? shared [(b,some c)] 0 1 [edge] | throw (IO.userError "pinned bridge")
    let some plan := prepare? shared [(b,some c)] 0 1 | throw (IO.userError "bridge orientation")
    unless pinned.map symbol == [if plan.cis then "z" else "e"] do throw (IO.userError "pinned bridge hand")
  IO.println "both planar pairings passed on ordinary butene and on the shared-donor bridge, including an absolute pin"

def run (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected saved JSONL")
  let mut total := 0
  let mut names := []
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let r ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Record))
    total := total + (← runRecord r)
    names := r.family :: names
  unless names.Perm ["endo","population","dependent"] && total == 843 do throw (IO.userError "incomplete panel")
  checkRemainingPlans
  let failed : Plan := ⟨true,.donors 0 (.node .absent .nil) (.node .absent .nil),.ranked⟩
  unless (failed.outcomes []).map symbol == ["unavailable"] do throw (IO.userError "failed comparison became a tie")
  IO.println s!"{total} exact sets agree; all contradiction and unavailable-comparison controls passed"

end RelativeTreeReplay

def main := RelativeTreeReplay.run
