import TetraStereo.Engine.RingDonorRoutes

/-! Compare both choices of a shared construction root on frozen coordinate panels. -/
namespace BondOrientationWitness
open TetraStereo.OneCenter TetraStereo.Engine RingDonorRoutes

private structure Sample where
  seed : Nat
  points : List (List Int)
  deriving Lean.FromJson

private structure Panel where
  name : String
  carbons : Nat
  bonds : List (List Nat)
  samples : List Sample
  deriving Lean.FromJson

private structure Case where
  name : String
  atoms : List String
  bonds : List (List Nat)
  points : List (List Int)
  deriving Lean.FromJson

private def molecule (atoms : List String) (bonds : List (List Nat)) : RawMolecule where
  atoms := atoms.map fun s => if s == "C" then .aliphatic .C else .aliphatic .H
  bonds := bonds.map fun b => ⟨b[0]!,b[1]!,if b[2]! == 2 then .double else .single⟩

private def symbol : Option BlueBookP91.Descriptor → String
  | some .capitalZ => "Z" | some .capitalE => "E"
  | some .seqCis => "z" | some .seqTrans => "e"
  | none => "-" | some v => reprStr v

private def emitCase (name : String) (s : Sample) (m : RawMolecule) (p q : Nat) : IO Unit := do
  let geom : SpatialConfiguration := ⟨s.points.map fun v => ⟨(v[0]! : Int),(v[1]! : Int),(v[2]! : Int)⟩⟩
  let some (a,b,c,d,cis) := axisFrame? m geom p q | throw (IO.userError "degenerate frame")
  let lf := pattern? m geom p q a []
  let le := pattern? m geom p q a [q]
  let rf := pattern? m geom q p c []
  let re := pattern? m geom q p c [p]
  for mirror in [false,true] do
    let orient := fun (v : Pattern) => if mirror then (v.2,v.1) else v
    let label := fun (x y : Option Pattern) => do return planar cis (orient (← x)) (orient (← y))
    let seniors := fun (x y : Option Pattern) => (do
      let l := (orient (← x)).1
      let r := (orient (← y)).1
      return s!"{if l then a else b},{if r then c else d}" : Option String).getD "-"
    let fresh := label lf rf
    let forward := label lf re
    let reverse := label le rf
    let entered := label le re
    if let (some u,some v,some w) := (fresh,forward,reverse) then
      unless fourth? u v w == entered do throw (IO.userError "fourth descriptor mismatch")
    IO.println (String.intercalate "\t" [name,toString s.seed,toString mirror.toNat,
      symbol forward,symbol reverse,seniors lf re,seniors le rf,symbol fresh,symbol entered])

def run (group : String) : IO Unit := do
  IO.println "family\tseed\tmirror\tforward\treverse\tforward_seniors\treverse_seniors\tfresh\tentered"
  let mut count := 0
  for line in (include_str "random-rings/alkene-auxiliaries/donor-panels.jsonl").splitOn "\n" do
    if line.isEmpty then continue
    let g ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Panel))
    if group == "alkyl" || (group == "dependent" && g.name != "dependent") ||
        (group == "other-donors" && g.name == "dependent") then continue
    let some first := g.samples.head? | throw (IO.userError "empty panel")
    let m := molecule (List.replicate g.carbons "C" ++ List.replicate (first.points.length-g.carbons) "H") g.bonds
    unless (m.bonds.filter fun e => e.kind == .double).map (fun e => (e.source,e.target)) == [(0,1)]
      do throw (IO.userError "unexpected panel axis")
    for s in g.samples do
      emitCase g.name s m 0 1
      count := count+1
  for line in (include_str "random-rings/endocyclic-closure/cases.jsonl").splitOn "\n" do
    if line.isEmpty || (group != "all" && group != "alkyl") then continue
    let g ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Case))
    if !(["exocyclic-003","didecyl-cis","didecyl-trans"].contains g.name) then continue
    unless g.atoms.all (fun e => e == "C" || e == "H") do throw (IO.userError "unexpected octyl elements")
    let [axis] := g.bonds.filter (fun e => e[2]! == 2) | throw (IO.userError "expected one comparator bond")
    emitCase (if g.name == "exocyclic-003" then "octyl" else g.name) ⟨0,g.points⟩
      (molecule g.atoms g.bonds) axis[0]! axis[1]!
    count := count+1
  let expected := match group with
    | "all" => 171 | "alkyl" => 3 | "dependent" => 64 | _ => 104
  unless count == expected do throw (IO.userError s!"expected {expected} fixtures, found {count}")

end BondOrientationWitness
def main (args : List String) : IO Unit := do
  match args with
  | [] => BondOrientationWitness.run "all"
  | [s] =>
    unless ["other-donors","dependent","alkyl"].contains s do throw (IO.userError "unknown fixture group")
    BondOrientationWitness.run s
  | _ => throw (IO.userError "expected at most one fixture group")
