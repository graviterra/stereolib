import TetraStereo.Engine.RingRelativeDonor

/-! Use the atom and bond records actually decoded from coordinate-free
CXSMILES. Canonical writing can invert every representative of an AND group. -/
namespace RelativeDonorReplay
open TetraStereo.OneCenter TetraStereo.Engine RingRelativeDonor

private structure Site where
  atom : Nat
  clockwise : Bool
  rays : List Nat
  deriving Lean.FromJson

private structure Record where
  family : String
  seed : Nat
  mirror : Nat
  atoms : List String
  bonds : List (List Nat)
  p : Nat
  q : Nat
  cis : Bool
  sites : List Site
  groups : List (List Nat)
  allowed : List String
  deriving Lean.FromJson

private def normalize? (m : RawMolecule) (ss : List Site) (r : Rays) : Option (Nat × Bool) := do
  let [site] := ss.filter fun s => decide (s.rays.Perm r.order) | none
  guard (r.order.Nodup && site.rays == m.writtenNeighbors site.atom)
  let indices := r.order.map site.rays.idxOf
  let inversions := indices.zipIdx.foldl (fun n (a,i) => n + ((indices.drop (i+1)).filter (· < a)).length) 0
  return (site.atom,site.clockwise != (inversions % 2 == 1))

private def check (r : Record) : IO Unit := do
  unless r.atoms.all (fun a => a == "C" || a == "H") do throw (IO.userError "unknown element")
  let m : RawMolecule := {
    atoms := r.atoms.map fun a => .aliphatic (if a == "C" then .C else .H)
    bonds := r.bonds.map fun e => ⟨e[0]!,e[1]!,if e[2]! == 2 then .double else .single⟩ }
  let [f] := RingAlkeneAuxiliary.frames m | throw (IO.userError "expected monoalkene")
  unless f.p == r.p && f.q == r.q do throw (IO.userError "unexpected directed axis")
  let rs : RingAlkeneAuxiliary.Readings := [(f,some r.cis)]
  let some (b,face) := prepareSpecification? m rs r.p r.q | throw (IO.userError "not an eligible two-donor plan")
  let some (l,x) := normalize? m r.sites b.left | throw (IO.userError "left donor missing")
  let some (t,y) := normalize? m r.sites b.right | throw (IO.userError "right donor missing")
  let sameGroup := r.groups.any fun group => group.contains l && group.contains t
  let e : Relation Rays := ⟨b.left,b.right,x != y⟩
  let obs := if sameGroup then [e] else []
  let ans := fromSpecification? m rs r.p r.q obs
  let allowed := match ans with
    | some (.assigned .E) => ["E"]
    | some (.assigned .Z) => ["Z"]
    | some .undetermined => ["E","Z"]
    | _ => []
  unless allowed == r.allowed do throw (IO.userError s!"{r.family} seed {r.seed}: {allowed} vs {r.allowed}")
  unless sameGroup == (allowed.length == 1) do throw (IO.userError "unexpected determinacy")
  if sameGroup then
    let reversed : Rays := { b.left with a := b.left.b, b := b.left.a }
    let chain : List (Relation Rays) := [⟨b.left,reversed,true⟩,⟨reversed,b.right,!e.different⟩]
    unless b.read chain face == b.read obs face &&
        b.read (⟨b.left,b.right,!e.different⟩::chain) face == .inconsistent do
      throw (IO.userError "failed indirect or inconsistent parity test")

def run (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected exported JSONL")
  let mut count := 0
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.isEmpty then continue
    let r ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Record))
    check r
    count := count+1
  unless count == 32 do throw (IO.userError "incomplete replay")
  IO.println "32 coordinate-free molecular plans agree with all allowed group inversions; 16 indirect and contradictory controls passed"

end RelativeDonorReplay

def main := RelativeDonorReplay.run
