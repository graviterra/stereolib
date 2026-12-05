import TetraStereo.Engine.RingRelativeOrdered

namespace RelativeOrderedReplay
open TetraStereo.OneCenter TetraStereo.Engine RingRelativeOrdered

private structure Site where
  atom : Nat
  rays : List Nat
  clockwise : Bool
  deriving Lean.FromJson

private structure Request where
  groups : List Nat
  allowed : List String
  deriving Lean.FromJson

private structure Record where
  family : String
  seed : Nat
  atoms : List String
  bonds : List (List Nat)
  p : Nat
  q : Nat
  cis : Bool
  sites : List Site
  requests : List Request
  deriving Lean.FromJson

private def name : Option BlueBookP91.Descriptor → String
  | none => "-"
  | some .seqCis => "z"
  | some .seqTrans => "e"
  | some .capitalZ => "Z"
  | some .capitalE => "E"
  | _ => "unexpected"

private def site? (m : RawMolecule) (s : Site) : Option (Lit Key × Bool) := do
  guard (s.rays == m.writtenNeighbors s.atom && s.rays.Nodup)
  let [a,b,c,d] := s.rays | none
  return (token ⟨a,b,c,d⟩,s.clockwise)

private def constraints (sites : List (Lit Key × Bool)) (groups : List Nat) := Id.run do
  let mut seen : List (Nat × (Lit Key × Bool)) := [(0,(anchor,false))]
  let mut obs : List (RingRelativeDonor.Relation Key) := []
  for ((site,cw),group) in sites.zip groups do
    match seen.lookup group with
    | some (prev,pw) => obs := edge site prev (cw != pw) :: obs
    | none => seen := (group,(site,cw)) :: seen
  return obs

private def marginal (e : End) (es : List (RingRelativeDonor.Relation Key)) : List Selection :=
  (e.paths.filterMap fun c => if (RingRelativeDonor.compile (es ++ c.constraints)).isSome
    then some c.selection else none).dedup

private def runRecord (r : Record) : IO (Nat × Nat) := do
  let m : RawMolecule := {
    atoms := r.atoms.map fun a => .aliphatic (if a == "C" then .C else .H)
    bonds := r.bonds.map fun b => ⟨b[0]!,b[1]!,if b[2]! == 2 then .double else .single⟩ }
  let [f] := RingAlkeneAuxiliary.frames m | throw (IO.userError "expected one C=C")
  unless f.p == r.p && f.q == r.q do throw (IO.userError "unexpected C=C orientation")
  let rs : RingAlkeneAuxiliary.Readings := [(f,some r.cis)]
  let some p := prepare? m rs r.p r.q | throw (IO.userError s!"unrecognized {r.family} {r.seed}")
  let some sites := r.sites.mapM (site? m) | throw (IO.userError "invalid donor incidences")
  let mut over := 0
  let mut demo := false
  for req in r.requests do
    unless sites.length == req.groups.length do throw (IO.userError "group length mismatch")
    let obs := constraints sites req.groups
    let labels := p.labels obs
    unless (labels.map name).Perm req.allowed do
      throw (IO.userError s!"{r.family} {r.seed} {req.groups}: {labels.map name} vs {req.allowed}")
    let a := marginal p.left obs
    let b := marginal p.right obs
    let independent := (a.flatMap fun x => b.map fun y => combine p.cis x y).dedup
    unless labels.all independent.contains do throw (IO.userError "lost an attainable pair")
    if labels.length < independent.length then
      over := over+1
      if !demo && r.family == "mixed" && r.seed == 76190 && labels.length == 1 then
        IO.println s!"mixed {r.seed}, donor atoms {r.sites.map Site.atom}, groups {req.groups}, joint {labels.map name}, independent {independent.map name}"
        demo := true
  return (r.requests.length,over)

def run (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected exported JSONL")
  let mut total := 0
  let mut over := 0
  let mut n := 0
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.isEmpty then continue
    let r ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Record))
    let (tested,extra) ← runRecord r
    total := total+tested
    over := over+extra
    n := n+1
  unless n == 72 && total == 646 && over > 0 do throw (IO.userError "incomplete group replay")
  IO.println s!"{total} feasible outcome sets checked on {n} coordinate tables; independently combining endpoint selections adds impossible labels on {over} requests"

end RelativeOrderedReplay

def main := RelativeOrderedReplay.run
