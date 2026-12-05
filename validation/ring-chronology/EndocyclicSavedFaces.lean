import EndocyclicFreshFace

/-! Replay the two original explicit-hydrogen geometries and exchange one
pair of endpoint coordinates as a geometric intervention. -/
namespace EndocyclicSavedFaces
open TetraStereo.OneCenter TetraStereo.Engine
open RingAlkeneConfiguration

private structure Fixture where
  name : String
  atoms : List String
  bonds : List (List Nat)
  points : List (List Int)
  deriving Lean.FromJson

private def decode (f : Fixture) : Option (RawMolecule × SpatialConfiguration) := do
  let atoms ← f.atoms.mapM fun a => match a with
    | "C" => some (AtomSpec.aliphatic .C)
    | "H" => some (.aliphatic .H)
    | _ => none
  let bonds ← f.bonds.mapM fun b => do
    let [a,v,order] := b | none
    let kind ← match order with
      | 1 => some ParsedBondKind.single
      | 2 => some .double
      | _ => none
    return (⟨a,v,kind⟩ : RawBond)
  let positions ← f.points.mapM fun p => do
    let [x,y,z] := p | none
    return (⟨(x:ℚ)/10000,(y:ℚ)/10000,(z:ℚ)/10000⟩ : CartesianPoint3)
  guard (positions.length == atoms.length)
  return ({atoms := atoms, bonds := bonds},⟨positions⟩)

private def replay (f : Fixture) (a b : Nat) : IO Unit := do
  let some (m,g) := decode f | throw (IO.userError s!"invalid fixture {f.name}")
  let p := min a b
  let q := max a b
  let some fr := frame? m p q | throw (IO.userError "missing cyclic bond frame")
  let ring := fr.val.rightRing
  let other := fr.val.rightOther
  let some x := g.positions[ring]? | throw (IO.userError "missing ring coordinate")
  let some y := g.positions[other]? | throw (IO.userError "missing exterior coordinate")
  let flipped : SpatialConfiguration := ⟨(g.positions.set ring y).set other x⟩
  for (name,geom,want) in [("saved",g,AlkeneEZ.Z),("exchanged",flipped,AlkeneEZ.E)] do
    let some report := RingAlkeneConfiguration.fromRaw? m geom p q | throw (IO.userError "missing report")
    let some ranks := report.cip? | throw (IO.userError "missing construction comparison")
    let some fresh := endpointRootedBond? m geom a b | throw (IO.userError "missing fresh reading")
    unless fresh == want && ranks.independent == fresh && ranks.bothEntered != fresh &&
        report.preferred?.isNone do throw (IO.userError s!"unexpected reading {f.name} {name}")
    IO.println s!"{f.name}\t{name}\t{if fresh == .Z then "Z" else "E"}\t{if ranks.bothEntered == .Z then "Z" else "E"}\tunassigned"

#eval show IO Unit from do
  let data := include_str "random-rings/endocyclic-closure/cases.jsonl"
  let mut seen : List String := []
  IO.println "fixture\tcoordinates\tfresh\tentered\tpreferred"
  for line in data.splitOn "\n" do
    unless line.isEmpty do
      let f ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Fixture))
      if f.name == "exocyclic-003" || f.name == "decyl-0" then
        let (a,b) := if f.name == "decyl-0" then (35,16) else (13,7)
        replay f a b
        seen := f.name :: seen
  unless seen.isPerm ["decyl-0","exocyclic-003"] do throw (IO.userError "missing or repeated fixture")

end EndocyclicSavedFaces
