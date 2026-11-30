import TetraStereo.Engine.RingAlkeneLocality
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
    | "Cl" => pure Element.Cl
    | "Br" => pure Element.Br
    | "I" => pure Element.I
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

private def endocyclicLabel (m : RawMolecule) (g : SpatialConfiguration) : IO String :=
  match RingEndocyclicClosure.stableFromRaw? m g with
  | some (.assigned .E) => pure "E"
  | some (.assigned .Z) => pure "Z"
  | some .omitted => pure "-"
  | none => pure "?"

private def ez : AlkeneEZ → String
  | .E => "E"
  | .Z => "Z"

private def alternatives (x : RingEndocyclicClosure.Alternatives) :=
  s!"{ez x.independent}/{ez x.bothEntered}/{ez x.firstRoot}/{ez x.secondRoot}"

private def closureLabel (m : RawMolecule) (g : SpatialConfiguration) : IO String :=
  match RingEndocyclicClosure.fromRaw? m g with
  | some (.invariant d) => pure (ez d)
  | some (.byExchange d x) => pure s!"sym-{ez d}={alternatives x}"
  | some (.sensitive x) => pure (alternatives x)
  | some .omitted => pure "-"
  | none => pure "?"

private def ringConfiguration (m : RawMolecule) (g : SpatialConfiguration) (p q : Nat) : String :=
  match RingAlkeneConfiguration.fromRaw? m g p q with
  | none => "outside"
  | some r =>
    let side := match r.ringGeometry? with
      | some .cis => "cis" | some .trans => "trans" | none => "?"
    let pin := match r.preferred? with
      | some .omitted => "omit" | some (.assigned d) => ez d | none => "?"
    s!"{r.frame.path.length} {r.frame.doubleCount m} {side} {(r.cip?.map alternatives).getD "?"} " ++
      s!"{(r.withoutAxisDuplicate?.map ez).getD "?"} {pin}"

def replay (s : Sample) (endocyclic closure configuration : Bool := false) : IO Unit := do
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
  if configuration then
    let flipped := {m with bonds := m.bonds.map fun b =>
      if b.kind == .double then ⟨b.target,b.source,b.kind⟩ else b}
    for b in bonds.filter (fun b => b.kind == .double) do
      let readRow := fun graph coords => ringConfiguration graph coords b.source b.target
      if let some result := RingAlkeneConfiguration.fromRaw? m g b.source b.target then
        let p := min b.source b.target
        let q := max b.source b.target
        let f := result.frame
        for site in ([⟨m,p,q,f.leftRing,f.leftOther⟩,⟨m,q,p,f.rightRing,f.rightOther⟩] :
            List RingAlkeneLocality.Site) do
          unless (RingAlkeneLocality.checkedDetachment? site).isSome do
            throw (IO.userError s!"{s.name}: detached fragment differs at {site.near}")
        if let some a := result.cip? then
          unless RingAlkeneConfiguration.endpointRootedBond? m g p q == some a.independent do
            throw (IO.userError s!"{s.name}: endpoint-rooted descriptor differs for {p}-{q}")
          unless RingAlkeneLocality.detachedBond? m g p q == some a.bothEntered do
            throw (IO.userError s!"{s.name}: independent fragment descriptor differs for {p}-{q}")
      let row := readRow m g
      unless row == readRow m reflected && row == readRow flipped g && row == readRow flipped reflected do
        throw (IO.userError s!"{s.name}: presentation-dependent cyclic bond {b.source}-{b.target}")
      out.putStrLn s!"{s.name} {b.source}-{b.target} {row}"
    return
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
    let readBond := if closure then closureLabel else if endocyclic then endocyclicLabel else bondLabel
    let original ← readBond m g
    let reflectedBond ← readBond m reflected
    if closure then
      let reversed := {m with bonds := m.bonds.map fun edge =>
        if edge.kind == .double then ⟨edge.target,edge.source,edge.kind⟩ else edge}
      let swapped ← readBond reversed g
      let swappedMirror ← readBond reversed reflected
      out.putStrLn s!"{s.name} bond {original} {reflectedBond} {swapped} {swappedMirror}"
    else
      out.putStrLn s!"{s.name} bond {original} {reflectedBond}"
  out.flush

end RandomRingReplay

def main (args : List String) : IO Unit := do
  let (path,endocyclic,closure,configuration) ← match args with
    | [path] => pure (path,false,false,false)
    | ["--endocyclic",path] => pure (path,true,false,false)
    | ["--endocyclic-closure",path] => pure (path,true,true,false)
    | ["--ring-configuration",path] => pure (path,false,false,true)
    | _ => throw (IO.userError "expected [--endocyclic|--endocyclic-closure|--ring-configuration] and a JSONL corpus path")
  for line in (← IO.FS.readFile path).splitOn "\n" do
    unless line.isEmpty do
      let parsed ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson?)
      RandomRingReplay.replay parsed endocyclic closure configuration
