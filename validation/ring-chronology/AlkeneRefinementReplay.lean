import TetraStereo.Engine.RingAlkeneUniformOrder

namespace AlkeneRefinementReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneRefinement
open RingAlkeneUniformOrder
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

private def read (rank : Rank) (m : RawMolecule) (g : SpatialConfiguration) (p q : Nat) (entered : Bool) :=
  (frame m g p q).bind fun f => bond rank f entered entered

private theorem liftRead {m g p q e z} (late : Later)
    (h : read (atomic m) m g p q e = some z) :
    read (pair late m) m g p q e = some z := by
  obtain ⟨f,hit,ok⟩ := Option.bind_eq_some_iff.mp h
  simp [read,hit,strict_bond _ _ _ _ ok late]

private def collision (m : RawMolecule) (g : SpatialConfiguration) (p q : Nat) (rank : Rank) :=
  (read rank m g p q false,read rank m g p q true)

theorem liftCollision (late : Later) {m g p q}
    (h : collision m g p q (atomic m) = (some .Z,some .E)) :
    collision m g p q (pair late m) = (some .Z,some .E) :=
  Prod.ext (liftRead late (congrArg Prod.fst h)) (liftRead late (congrArg Prod.snd h))

private structure Saved where
  name : String
  atoms : List String
  bonds : List (List Nat)
  points : List (List Int)
  deriving Lean.FromJson

/-- Extract the two saved hydrocarbons at elaboration time so that the
kernel receives literal atom, bond and coordinate data from the archive. -/
elab "savedHydrocarbon%" name:str : term => do
  for line in (include_str "random-rings/endocyclic-closure/cases.jsonl").splitOn "\n" do
    unless line.isEmpty do
      let .ok f := Lean.Json.parse line >>= Lean.fromJson? (α := Saved) | throwError "invalid alkene fixture"
      if f.name == name.getString then
        unless f.atoms.all (fun a => a == "C" || a == "H") && f.points.length == f.atoms.length &&
            f.points.all (fun xyz => xyz.length == 3) &&
            f.bonds.all (fun b => b.length == 3 && (b[2]? == some 1 || b[2]? == some 2)) do
          throwError "invalid hydrocarbon records"
        return Lean.toExpr (f.atoms,f.bonds,f.points)
  throwError "missing hydrocarbon"

private abbrev Data := List String × List (List Nat) × List (List Int)
private def mol (e : Data) : RawMolecule where
  atoms := e.1.map fun a => AtomSpec.aliphatic (if a == "C" then .C else .H)
  bonds := e.2.1.map fun b => ⟨b[0]!,b[1]!,if b[2]! == 2 then .double else .single⟩
private def coords (e : Data) : SpatialConfiguration :=
  ⟨e.2.2.map fun p => ⟨((p[0]! : Int) : ℚ)/10000,((p[1]! : Int) : ℚ)/10000,
    ((p[2]! : Int) : ℚ)/10000⟩⟩

private def octyl := mol (savedHydrocarbon% "exocyclic-003")
private def octylCoords := coords (savedHydrocarbon% "exocyclic-003")
private def decyl := mol (savedHydrocarbon% "decyl-0")
private def decylCoords := coords (savedHydrocarbon% "decyl-0")

private def exportGraph (name : String) (m : RawMolecule) (g : SpatialConfiguration) (p q : Nat) : IO Unit := do
  let some f := frame m g p q | throw (IO.userError "invalid frame")
  let atoms := m.atoms.zipIdx.map fun (a,k) => s!"{m.atomZAt k}:{a.isotope?.getD 0}"
  let edges := m.bonds.map fun b => s!"{b.source}:{b.target}:{m.bondOrder b.source b.target}"
  IO.println s!"graph\t{name}\t{String.intercalate "," atoms}\t{String.intercalate "," edges}\t{f.p}:{f.q}:{f.a}:{f.c}:{if f.face then 1 else 0}"

private def saved (m : RawMolecule) (g : SpatialConfiguration) (p q : Nat) : IO Unit := do
  let reading := collision m g p q (atomic m)
  unless reading == (some .Z,some .E) do throw (IO.userError "unexpected Rule 1a readings")
  let full := collision m g p q (pair (completion RingMixedPrecedence.numeric compareCanonicalBranchKeys) m)
  unless full == reading do throw (IO.userError "unexpected full-key readings")
  unless (fromRaw? m g p q).isNone do throw (IO.userError "expected divergent layouts")
  exportGraph s!"saved-{p}-{q}" m g p q
  IO.println s!"axis {p}-{q} fresh/entered {repr reading}"

#eval saved octyl octylCoords 13 7
#eval saved decyl decylCoords 35 16

/-- Cyclohexane C-0 carries the exocyclic bond to C-1. Positions 3
and 5 are symmetry-related ring methylenes, one step past the terminal
ring neighbours. H-7 and H-8 are the exterior hydrogens on C-1. -/
private def isotopeRing (carbon deuterium : Option Nat) : RawMolecule := Id.run do
  let atoms := (List.range 9).map fun i =>
    if i < 7 then ({element := .C,isotope? := if carbon == some i then some 13 else none} : AtomSpec)
    else {element := .H,isotope? := if deuterium == some i then some 2 else none}
  let bonds := ([(0,2),(2,3),(3,4),(4,5),(5,6),(6,0),(1,7),(1,8)] : List (Nat × Nat)).map
    fun (i,j) => (⟨i,j,.single⟩ : RawBond)
  return ({atoms,bonds := ⟨0,1,.double⟩ :: bonds} : RawMolecule).withExplicitHydrogens

private def geom (m : RawMolecule) : SpatialConfiguration :=
  ⟨(List.range m.atomCount).map fun i => match i with
    | 0 => ⟨0,0,0⟩ | 1 => ⟨2,0,0⟩ | 2 => ⟨0,1,0⟩ | 6 => ⟨0,-1,0⟩
    | 7 => ⟨2,1,0⟩ | 8 => ⟨2,-1,0⟩ | _ => ⟨0,0,1⟩⟩

private def expected (c h : Option Nat) : Option AlkeneEZ := do
  let x ← c
  let y ← h
  return if (x == 3) == (y == 7) then .Z else .E

#eval show IO Unit from do
  for c in [none,some 3,some 5] do
    for h in [none,some 7,some 8] do
      let m := isotopeRing c h
      let some f := frame m (geom m) 0 1 | throw (IO.userError "missing isotope frame")
      let layouts := [Layout.fresh,.entered,.leftEntered,.rightEntered,.suppressed]
      unless atomic m [f.p] f.a f.b == some .eq && atomic m [f.q] f.c f.d == some .eq do
        throw (IO.userError "expected Rule 1a ties on both ends")
      let z := expected c h
      unless layouts.all (fun l => l.read (rank RingMixedPrecedence.compare?) m f == z) &&
          fromRaw? m (geom m) 0 1 == z do throw (IO.userError "unexpected isotope reading")
      IO.println s!"C={repr c} H={repr h} Rule1a=tied/tied consensus={repr z}"
      exportGraph s!"isotope-{c.getD 0}-{h.getD 0}" m (geom m) 0 1

end AlkeneRefinementReplay
