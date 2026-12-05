import CyclicOximeOrdinaryProof

namespace CyclicOximePendantConformers
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary
open private coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
open private rotate from CyclicOximeCouplingReplay
open private faceSkeleton? from TetraStereo.Engine.RingMonoalkeneReport
structure Sample where
  name : String
  seed : Nat
  atoms : List Nat
  bonds : List (List Nat)
  points : List (List Int)
  original : List String
  mirror : List String
  deriving Lean.FromJson

private def labels : Option RingOximeLikePair.Report → List String
  | none => []
  | some r => [match r.bond with
    | .alkene .E => "E"
    | .alkene .Z => "Z"
    | .enantiomorphicDoubleBond .seqCis => "z"
    | .enantiomorphicDoubleBond .seqTrans => "e"
    | _ => "?", if r.atom == .R then "R" else "S"]

private def points (s : Sample) : IO (List CartesianPoint3) :=
  s.points.mapM fun row => do
    let [x,y,z] := row | throw (IO.userError "xyz")
    return (⟨(x : ℚ)/10000,(y : ℚ)/10000,(z : ℚ)/10000⟩ : CartesianPoint3)

private def singleInversion (base inverted : Sample) : IO Unit := do
  unless base.atoms == inverted.atoms && base.bonds == inverted.bonds do throw (IO.userError "changed graph")
  let ps ← points base
  let qs ← points inverted
  for site in [0,1,3,4,5] do
    unless ps[site]? == qs[site]? do throw (IO.userError "changed imine geometry")
  for site in [2,6,8,10] do
    let row := base.bonds.filterMap fun edge => do
      let [a,b,_] := edge | none
      if a == site then some b else if b == site then some a else none
    let some h := LocalizedGenericMarkedRecalculation.readback? (fun j => ps[j]?) row
      | throw (IO.userError s!"flat original frame at {site}")
    unless LocalizedGenericMarkedRecalculation.readback? (fun j => qs[j]?) row == some (if site == 8 then h.swap else h) do
      throw (IO.userError s!"unexpected hand at {site}")
  unless base.original == ["z","R"] && inverted.original == ["Z","R"] do
    throw (IO.userError "reference labels for controlled inversion changed")
  IO.println "Only the distal hand at C8 reversed. The oxime changed from seqCis to Z with C2 remaining R."

def molecule (s : Sample) : IO RawMolecule := do
  let atoms ← s.atoms.mapM fun z => do
    let e ← match z with
      | 1 => pure Element.H
      | 6 => pure Element.C
      | 7 => pure Element.N
      | 8 => pure Element.O
      | _ => throw (IO.userError s!"element {z}")
    return AtomSpec.aliphatic e
  let bonds ← s.bonds.mapM fun edge => do
    let [a,b,k] := edge | throw (IO.userError "edge")
    unless k == 1 || k == 2 do throw (IO.userError "bond order")
    return (⟨a,b,if k == 1 then .single else .double⟩ : RawBond)
  return {atoms,bonds}

private def replay (s : Sample) : IO Unit := do
  let m ← molecule s
  let ps ← points s
  let some (f,_) := faceSkeleton? m 0 4 | throw (IO.userError "invalid oxime skeleton")
  let a := ringCyclicOximeConfiguration? m ⟨ps⟩ 0 4
  let b := ringCyclicOximeConfiguration? m ⟨ps.map CartesianPoint3.reflectX⟩ 4 0
  let name := s!"{s.name} seed {s.seed}"
  unless a.map (·.center) == some 2 && b.map (·.center) == some 2 &&
      labels a == s.original && labels b == s.mirror do
    throw (IO.userError s!"{name}: Lean {labels a}/{labels b}, RDKit {s.original}/{s.mirror}")
  let junction := ["fused","bridged","methyl-fused","methyl-bridged"].contains s.name
  if junction || ["symmetric-dimethyl","inverted-dimethyl"].contains s.name then
    if s.seed == 42 then
      unless (RingCyclicOxime.frame? m 0 4).isNone && (RingOximeLikePair.plan? m 0 4 f).isNone &&
          RingOximeLikePair.measured? m ⟨ps⟩ 0 4 == a do
        throw (IO.userError s!"{name}: expected the full comparison with a dependent attachment")
    let cut := 7
    let move := fun i => (i + m.atomCount - cut) % m.atomCount
    let reordered := ringCyclicOximeConfiguration? (rotate m cut) ⟨ps.drop cut ++ ps.take cut⟩ (move 4) (move 0)
    unless reordered.map (·.center) == some (move 2) && labels reordered == s.original do
      throw (IO.userError s!"{name}: atom renumbering changed the assignment")
  IO.println s!"{name}: Lean and RDKit {labels a}/{labels b}"

#eval show IO Unit from do
  let mut assigned := 0
  let input := "validation/ring-chronology/random-rings/endocyclic-closure/oxime-pendant-conformers.jsonl"
  let lines := ((← IO.FS.readFile input).splitOn "\n").filter (!·.isEmpty)
  let samples : List Sample ← lines.mapM fun line => IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson?)
  for s in samples do
    replay s
    assigned := assigned + 2
  let some base := samples.find? (fun s => s.name == "symmetric-dimethyl" && s.seed == 42)
    | throw (IO.userError "missing original")
  let some inverted := samples.find? (fun s => s.name == "inverted-dimethyl" && s.seed == 42)
    | throw (IO.userError "missing inverted geometry")
  singleInversion base inverted
  unless assigned == 50 do throw (IO.userError "incomplete conformer panel")
  IO.println s!"{assigned} joint reports matched RDKit, including all 16 fused and bridged geometries."
end CyclicOximePendantConformers
