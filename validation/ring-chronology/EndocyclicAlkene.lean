import TetraStereo.Engine.PublicAPI

/-! Saved 1,3-dimethylcyclodec-1-ene, a second embedding, and a
same-axis methyl-to-isopropyl priority inversion. -/
namespace EndocyclicAlkene
open TetraStereo.OneCenter TetraStereo.Engine
open RingEndocyclicReport
open RingMonoalkeneReport.Exocyclic (cisArm?)

private structure Fixture where
  name : String
  atoms : List String
  bonds : List (List Nat)
  points : List (List Int)
  deriving Lean.FromJson

private abbrev Entry := List String × List (List Nat) × List (List Int)

elab "endocyclicEntry%" name:str : term => do
  let data := include_str "random-rings/endocyclic/cases.jsonl"
  for line in data.splitOn "\n" do
    unless line.isEmpty do
      match Lean.Json.parse line >>= Lean.fromJson? (α := Fixture) with
      | .error msg => throwError "{msg}"
      | .ok f =>
        if f.name == name.getString then
          unless f.atoms.all (fun z => z == "C" || z == "H") &&
            f.bonds.all (fun b => b.length == 3 && (b[2]? == some 1 || b[2]? == some 2)) &&
            f.points.length == f.atoms.length && f.points.all (fun p => p.length == 3) do
            throwError "invalid endocyclic fixture"
          return Lean.toExpr ((f.atoms,f.bonds,f.points) : Entry)
  throwError "missing endocyclic fixture {name.getString}"

private def mol (e : Entry) : RawMolecule where
  atoms := e.1.map fun s => AtomSpec.aliphatic (if s == "C" then .C else .H)
  bonds := e.2.1.map fun b => ⟨b[0]!,b[1]!,if b[2]! == 2 then .double else .single⟩

private def coords (e : Entry) : SpatialConfiguration :=
  ⟨e.2.2.map fun p => ⟨((p[0]! : Int) : ℚ)/10000,((p[1]! : Int) : ℚ)/10000,
    ((p[2]! : Int) : ℚ)/10000⟩⟩

private def saved : Entry := endocyclicEntry% "endocyclic"
private def branched : Entry := endocyclicEntry% "isopropyl-same-axis"
private def other : Entry := endocyclicEntry% "endocyclic-012"
private def ringAxis : Axis := ⟨1,5,[1,25,9,24,31,21,8,30,26,5]⟩
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

theorem saved_topology : axis? (mol saved) = some ringAxis ∧
    RingMonoalkeneReport.supported (mol saved) = true ∧ (mol saved).atomCount = 34 := by
  decide +kernel

theorem first_decisions :
    order? (mol saved) 1 5 1 = none ∧ order? (mol saved) 1 5 2 = some (25,12) ∧
    order? (mol saved) 5 1 1 = some (26,13) := by decide +kernel

private def nextShell (p a : Nat) :=
  ((((mol saved).writtenNeighbors a).erase p).map (mol saved).atomZAt).insertionSort (· ≥ ·)

/-- The methyl and ring ligands tie at carbon, then CH₂ beats CH₃.
At the other end carbon beats hydrogen immediately. -/
theorem saved_atomic_numbers :
    [25,12,26,13].map (mol saved).atomZAt = [6,6,6,1] ∧
    nextShell 1 25 = [6,1,1] ∧ nextShell 1 12 = [1,1,1] := by decide +kernel

private theorem references :
    order? (mol saved) 1 5 8 = some (25,12) ∧
    order? (mol saved) 5 1 8 = some (26,13) := by decide +kernel

/-- For every coordinate table, the saved graph reduces to one four-sign
test in the physically ranked order. This includes incomplete or degenerate data. -/
theorem saved_every_geometry (g : SpatialConfiguration) :
    ringEndocyclicBondFromRaw? (mol saved) g = (do
      guard (g.positions.length == 34)
      let cis ← cisArm? (fun i => g.positions[i]?) 1 5 25 12 26 13
      return Reading.assigned (if cis then .Z else .E)) := by
  simp only [ringEndocyclicBondFromRaw?,RingEndocyclicClosure.stableFromRaw?,saved_topology.1,saved_topology.2.1,
    saved_topology.2.2,Bool.true_and,Option.bind_some,Option.bind_eq_bind]
  have policy : BlueBookP93.Cyclic.MonocyclicDoubleBondPolicy 10 1 =
      some .requireEZ := by decide
  simp [RingEndocyclicClosure.stableAxis?,policy,ringAxis,references]

theorem saved_reading :
    ringEndocyclicBondFromRaw? (mol saved) (coords saved) = some (.assigned .E) ∧
    RingMonoalkeneReport.row? (mol saved) (coords saved) 26 =
      some (26,some (.chiral .R,.chiral .S)) := by decide +kernel

/-- A correctly sized coordinate table with a collapsed axis carries no E/Z. -/
theorem collapsed_unknown :
    ringEndocyclicBondFromRaw? (mol saved)
      ⟨List.replicate 34 (⟨0,0,0⟩ : CartesianPoint3)⟩ = none := by
  rw [saved_every_geometry]
  decide +kernel

theorem saved_mirror :
    ringEndocyclicBondFromRaw? (mol saved) ⟨(coords saved).positions.map CartesianPoint3.reflectX⟩ =
      some (.assigned .E) := (RingEndocyclicClosure.stable_reflection _ _).trans saved_reading.1

private def correspondence : List Nat :=
  [2,17,16,30,6,18,8,11,3,32,21,25,27,31,24,26,33,4,29,19,22,7,10,5,1,20,0,12,14,9,15,28,23,13]

private def undirectedBonds (m : RawMolecule) (f : Nat → Nat) :=
  m.bonds.map fun bond =>
    let a := f bond.source
    let b := f bond.target
    (min a b,max a b,bond.kind)

/-- The E and Z fixtures are embeddings of the same constitution. The witness
permutes every atom and preserves every undirected bond including its order. -/
theorem same_constitution :
    (mol saved).atomCount = correspondence.length ∧
    correspondence.Perm (List.range (mol other).atomCount) ∧
    (correspondence.map (fun i => (mol other).atoms[i]?)) = (mol saved).atoms.map some ∧
    (undirectedBonds (mol saved) (fun i => correspondence[i]!)).Perm
      (undirectedBonds (mol other) id) := by decide +kernel

theorem other_embedding :
    ringEndocyclicBondFromRaw? (mol other) (coords other) = some (.assigned .Z) := by decide +kernel

/-- All six coordinates used by the bond test agree. Replacing methyl with
isopropyl swaps just the first priority pair and changes the resulting E to Z. -/
theorem priority_inversion :
    ([1,5,25,12,26,13].map fun i => (coords branched).positions[i]?) =
      ([1,5,25,12,26,13].map fun i => (coords saved).positions[i]?) ∧
    order? (mol branched) 1 5 2 = some (12,25) ∧ order? (mol branched) 5 1 1 = some (26,13) ∧
    ringEndocyclicBondFromRaw? (mol branched) (coords branched) = some (.assigned .Z) := by
  decide +kernel

end EndocyclicAlkene

assert_kernel_only EndocyclicAlkene.saved_topology
assert_kernel_only EndocyclicAlkene.first_decisions
assert_kernel_only EndocyclicAlkene.saved_every_geometry
assert_kernel_only EndocyclicAlkene.saved_reading
assert_kernel_only EndocyclicAlkene.saved_mirror
assert_kernel_only EndocyclicAlkene.other_embedding
assert_kernel_only EndocyclicAlkene.priority_inversion
assert_kernel_only EndocyclicAlkene.saved_atomic_numbers
assert_kernel_only EndocyclicAlkene.collapsed_unknown
assert_kernel_only EndocyclicAlkene.same_constitution
