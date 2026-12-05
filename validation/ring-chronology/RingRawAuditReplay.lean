import RingRawClosureAudit
import EndocyclicMethylMove
import TetraStereo.Engine.PublicAPI

/-! Replay archived polyene reports, the methyl migration, and three
controls distinguishing equality, failed traversal and naming omission. -/
namespace RingRawAuditReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneSphereAudit
open RingAlkeneConfiguration RingEndocyclicClosure
open private controls from EndocyclicDialkylSweep

private structure Fixture where
  name : String
  atoms : List String
  bonds : List (List Nat)
  points : List (List Int)
  deriving Lean.FromJson

private def decode (f : Fixture) : Option (RawMolecule × SpatialConfiguration) := do
  let atoms ← f.atoms.mapM fun s => match s with
    | "C" => some (.aliphatic .C : AtomSpec)
    | "H" => some (.aliphatic .H)
    | "F" => some (.aliphatic .F)
    | "O" => some (.aliphatic .O)
    | _ => none
  let bonds ← f.bonds.mapM fun row => do
    let [a,b,n] := row | none
    guard (n == 1 || n == 2)
    return (⟨a,b,if n == 1 then .single else .double⟩ : RawBond)
  let points ← f.points.mapM fun row => do
    let [x,y,z] := row | none
    return (⟨(x:ℚ)/10000,(y:ℚ)/10000,(z:ℚ)/10000⟩ : CartesianPoint3)
  guard (points.length == atoms.length)
  return ({atoms,bonds},⟨points⟩)

private def ez : AlkeneEZ → String | .E => "E" | .Z => "Z"

private def line (m : RawMolecule) : Option Report → String
  | none => "outside"
  | some r =>
    let face := match r.ringGeometry? with | some .cis => "cis" | some .trans => "trans" | none => "?"
    let readings := r.cip?.map (fun a => String.intercalate "/" ([a.independent,a.bothEntered,a.firstRoot,a.secondRoot].map ez))
    let preferred := match r.preferred? with | some (.assigned d) => ez d | some .omitted => "omit" | none => "?"
    s!"{r.frame.path.length} {r.frame.doubleCount m} {face} {readings.getD "?"} {(r.withoutAxisDuplicate?.map ez).getD "?"} {preferred}"

private def pretty (ringFirst : Bool) : Option Decision → String
  | none => "missing"
  | some .tied => "tie"
  | some (.first k left) => s!"{k+1}/{if left == ringFirst then "ring" else "outer"}"

private def fields (s : Audit) : String :=
  let format (tr : Option EndTrace) (ring : Nat) := match tr with
    | none => ["missing","missing"]
    | some t => [pretty (t.a == ring) t.fresh,pretty (t.a == ring) t.entered]
  String.intercalate "\t" (format s.leftEnd s.frame.leftRing ++ format s.rightEnd s.frame.rightRing ++
    [pretty true s.noPiLeft,pretty true s.noPiRight])

private def replay (fixtures archive : String) : IO Unit := do
  let mut got := []
  for row in fixtures.splitOn "\n" do
    unless row.isEmpty do
      let f ← IO.ofExcept (Lean.Json.parse row >>= Lean.fromJson? (α := Fixture))
      let some (m,g) := decode f | throw (IO.userError s!"bad input {f.name}")
      for edge in m.bonds do
        if edge.kind == .double then
          let i := edge.source
          let j := edge.target
          let observed := ringAlkeneSphereAudit? m i j
          let result := observed.map (fun a => a.report (fun k => g.positions[k]?) (min i j) (max i j))
          let existing := RingAlkeneConfiguration.fromRaw? m g i j
          unless result == existing do throw (IO.userError s!"report mismatch {f.name} {i}-{j}")
          let rendered := s!"{f.name} {i}-{j} {line m result}"
          got := rendered :: got
          IO.println (rendered ++ "\t" ++ ((observed.map fields).getD "outside"))
  unless got.reverse == (archive.splitOn "\n").filter (!·.isEmpty) do throw (IO.userError "archived report mismatch")

private def savedClosures (fixtures : String) : IO Unit := do
  let mut hits := []
  for row in fixtures.splitOn "\n" do
    unless row.isEmpty do
      let f ← IO.ofExcept (Lean.Json.parse row >>= Lean.fromJson? (α := Fixture))
      if f.name == "exocyclic-003" || f.name == "decyl-0" then
        let some (m,g) := decode f | throw (IO.userError s!"bad saved closure {f.name}")
        let [axis] := m.bonds.filter (·.kind == .double) | throw (IO.userError "saved axis")
        let p := min axis.source axis.target
        let q := max axis.source axis.target
        let some s := ringAlkeneSphereAudit? m p q | throw (IO.userError "saved audit")
        let r := s.report (fun z => g.positions[z]?) p q
        let depth := if f.name == "decyl-0" then 10 else 8
        let fresh (t : Option EndTrace) (ring : Nat) := t.any fun e =>
          e.fresh == some (.first (depth-1) (e.a == ring))
        unless (fresh s.leftEnd s.frame.leftRing || fresh s.rightEnd s.frame.rightRing) &&
            some r == RingAlkeneConfiguration.fromRaw? m g p q && r.preferred?.isNone &&
            (r.cip?.map (fun v => (v.independent,v.bothEntered))) == some (.Z,.E) do
          throw (IO.userError s!"saved closure changed {f.name}")
        hits := f.name :: hits
        IO.println s!"saved-{f.name} {line m (some r)}\t{fields s}"
  unless hits.mergeSort == ["decyl-0","exocyclic-003"] do throw (IO.userError "missing saved closure")

private def controlsReplay : IO Unit := do
  let iso : RawMolecule := {
    atoms := [.aliphatic .C,.aliphatic .C,{element := .C, isotope? := some 13}]
    bonds := [⟨0,1,.single⟩,⟨0,2,.single⟩]}
  let m := iso.withExplicitHydrogens
  let some x := armKey? m [0] 1 | throw (IO.userError "light key")
  let some y := armKey? m [0] 2 | throw (IO.userError "heavy key")
  unless raw? m [0] 1 2 == some .tied && compareCanonicalBranchKeys x y == .lt &&
      (raw? m [0,1,0] 1 2).isNone do throw (IO.userError "isotope tie or repeated history")
  IO.println "isotope-control\tRule1a=tie\tcomplete-key=13C-senior\trepeated-history=missing"
  for (tag,raw) in [("before",EndocyclicMethylMove.beforeMove),("after",EndocyclicMethylMove.afterMove)] do
    let graph := raw.withExplicitHydrogens
    let some a := ringAlkeneSphereAudit? graph 1 0 | throw (IO.userError "migration audit")
    let degenerate : SpatialConfiguration := ⟨List.replicate graph.atomCount ⟨0,0,0⟩⟩
    for g in [controls graph 8 true,controls graph 8 false,degenerate,⟨[]⟩] do
      unless RingAlkeneSphereAudit.fromRaw? graph g 1 0 == RingAlkeneConfiguration.fromRaw? graph g 1 0 do
        throw (IO.userError "methyl migration control")
    IO.println s!"methyl-{tag}\t{fields a}"

#eval show IO Unit from do
  replay (include_str "random-rings/cyclic-alkene-configuration/cases.jsonl")
    (include_str "random-rings/cyclic-alkene-configuration/cases.expected.tsv")
  replay (include_str "random-rings/cyclic-alkene-configuration/holdouts.jsonl")
    (include_str "random-rings/cyclic-alkene-configuration/holdouts.expected.tsv")
  savedClosures (include_str "random-rings/endocyclic-closure/cases.jsonl")
  controlsReplay

end RingRawAuditReplay
