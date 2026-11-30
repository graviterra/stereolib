import TetraStereo.Engine.RingEndocyclicClosure

/-! Exact molecular witnesses for the first decision at the far alkene carbon. -/
namespace EndocyclicClosureWitness
open TetraStereo.OneCenter TetraStereo.Engine
open RingEndocyclicClosure
open RingMonoalkeneReport.Exocyclic (cisArm?)

private structure Fixture where
  name : String
  atoms : List String
  bonds : List (List Nat)
  points : List (List Int)
  deriving Lean.FromJson

private abbrev Entry := List String × List (List Nat) × List (List Int)

elab "closureEntry%" name:str : term => do
  let data := include_str "random-rings/endocyclic-closure/cases.jsonl"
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


private def saved : Entry := closureEntry% "decyl-0"
private def m := mol saved

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private def compareAt? (raw : RawMolecule) (a b : Nat) (history : List Nat) (depth : Nat) : Option Ordering := do
  let ring ← armKey? raw history a
  let tail ← armKey? raw history b
  return RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel
    (ring.rule1a.take depth) (tail.rule1a.take depth)

/-- The same nine tied spheres lead to opposite strict comparisons at sphere ten. -/
theorem decisive_sphere :
    compareAt? m 30 38 [35] 9 = some .eq ∧ compareAt? m 30 38 [35] 10 = some .gt ∧
    compareAt? m 30 38 [16,35] 9 = some .eq ∧ compareAt? m 30 38 [16,35] 10 = some .lt := by
  decide +kernel

/-- Read the last outward step from methylene carbon 50. A return to an
already visited partner is visible even though occurrence? admits only real
sites. The children identify both copies of carbon 35 at the fresh endpoint. -/
private def far? (history : List Nat) : Option (RawMolecule.CanonicalNodeProvenance ×
    List (Nat × RawMolecule.CanonicalNodeProvenance)) := do
  let before ← RingChemicalPriority.occurrence? m (history ++ [35,30,15,10,36,19,42,48,50])
  let far ← (m.canonicalChildren before).find? fun (c : RawMolecule.CanonicalBranchNode) => c.atom == 16
  return (far.provenance,(m.canonicalChildren far).map fun (c : RawMolecule.CanonicalBranchNode) => (c.atom,c.provenance))

theorem opposite_endpoint :
    far? [] = some (.realAtom,[(35,.ringDuplicate 0),(35,.multipleBondDuplicate 9),(56,.realAtom)]) ∧
    far? [16] = some (.ringDuplicate 0,[]) := by decide +kernel

theorem physical_orders :
    (order? m 35 16).map Subtype.val = some ⟨38,30,false,true⟩ ∧
    (order? m 16 35).map Subtype.val = some ⟨50,56,true,true⟩ := by decide +kernel

private def axis : RingEndocyclicReport.Axis := ⟨35,16,[35,30,15,10,36,19,42,48,50,16]⟩

private theorem axis_of_saved : RingEndocyclicReport.axis? m = some axis := by decide +kernel
private theorem saved_supported : RingMonoalkeneReport.supported m = true := by decide +kernel
private theorem coordinates_complete : ((coords saved).positions.length == m.atomCount) = true := by
  decide +kernel

private theorem right_geometry :
    cisArm? (fun i => (coords saved).positions[i]?) 35 16 38 30 50 56 = some false := by
  decide +kernel

theorem saved_alternatives :
    RingEndocyclicClosure.fromRaw? m (coords saved) = some (.sensitive ⟨.Z,.E,.Z,.E⟩) := by
  obtain ⟨l,hl,vl⟩ := Option.map_eq_some_iff.mp physical_orders.1
  obtain ⟨r,hr,vr⟩ := Option.map_eq_some_iff.mp physical_orders.2
  simp only [RingEndocyclicClosure.fromRaw?,saved_supported,coordinates_complete,
    Bool.and_self,guard,↓reduceIte,Option.bind_some,axis_of_saved,Option.bind_eq_bind]
  simp [readAxis?,axis,BlueBookP93.Cyclic.MonocyclicDoubleBondPolicy,hl,hr,vl,vr,right_geometry,
    classify,descriptor]

/-- Reversing the physical frame transposes the very same side-product test.
The two single-root calculations are exchanged. -/
theorem reversed_frame :
    cisArm? (fun i => (coords saved).positions[i]?) 16 35 50 56 38 30 = some false ∧
    classify m 16 35 ⟨50,56,true,true⟩ ⟨38,30,false,true⟩ false = .sensitive ⟨.Z,.E,.E,.Z⟩ :=
  ⟨(RingMonoalkeneReport.Exocyclic.cis_transpose ..).trans right_geometry,rfl⟩

/-- Every transported choice among the two actual exterior ligands gives
the same coordinate reading in these end-exchanging graphs. -/
private def Forces (f : Entry) (p q a b x y : Nat) (d : AlkeneEZ) : Prop :=
  ∃ image, IsExchange (mol f) p q image ∧ image[a]? = some x ∧ image[b]? = some y ∧
    ((mol f).writtenNeighbors p).erase q = [a,b] ∧ ((mol f).writtenNeighbors q).erase p = [x,y] ∧
    ∀ first : Bool, (cisArm? (fun i => (coords f).positions[i]?) p q (if first then a else b)
        (if first then b else a) (if first then x else y) (if first then y else x)).map
        (fun cis => descriptor cis true true) = some d

private def balanced : Entry := closureEntry% "didecyl-cis"
theorem balanced_reading : Forces balanced 22 72 70 69 60 49 .Z := by
  refine ⟨[67,46,71,39,80,25,13,35,34,76,54,33,50,6,43,20,44,51,58,81,15,27,72,29,62,5,83,21,87,23,73,32,31,11,8,7,75,47,68,3,45,82,55,14,16,40,1,37,85,69,12,17,78,84,10,42,63,65,18,79,70,64,24,56,61,57,74,0,38,49,60,2,22,30,66,36,9,86,52,59,4,19,41,26,53,48,77,28],?_,by decide,by decide,by decide,by decide,?_⟩
  · decide +kernel
  · intro first
    rw [geometry_selection]
    cases first <;> decide +kernel

private def opposite : Entry := closureEntry% "didecyl-trans"
theorem balanced_trans : Forces opposite 60 81 14 8 9 84 .E := by
  refine ⟨[23,44,37,28,59,40,83,45,84,14,27,69,71,50,9,77,75,85,73,82,52,36,41,0,64,43,55,10,3,51,53,38,56,62,68,58,21,2,31,76,5,22,63,25,1,7,78,67,49,48,13,29,20,30,72,26,32,80,35,4,81,65,33,42,24,61,79,47,34,11,86,12,54,18,87,16,39,15,46,66,57,60,19,6,8,17,70,74],?_,by decide,by decide,by decide,by decide,?_⟩
  · decide +kernel
  · intro first
    rw [geometry_selection]
    cases first <;> decide +kernel

private def fork := mol (closureEntry% "exocyclic-040")

/-- In this branched cyclooctene the pendant remains tied even across the
fresh real alkene carbon's [6,6,1] row. It wins in the following sphere.
Cutting at the partner lets it win one sphere earlier. -/
theorem branched_through_closure :
    compareAt? fork 37 19 [48] 8 = some .eq ∧
    compareAt? fork 37 19 [48] 9 = some .gt ∧
    compareAt? fork 37 19 [36,48] 7 = some .eq ∧
    compareAt? fork 37 19 [36,48] 8 = some .gt := by decide +kernel

end EndocyclicClosureWitness
assert_kernel_only EndocyclicClosureWitness.decisive_sphere
assert_kernel_only EndocyclicClosureWitness.opposite_endpoint
assert_kernel_only EndocyclicClosureWitness.saved_alternatives
assert_kernel_only EndocyclicClosureWitness.reversed_frame
assert_kernel_only EndocyclicClosureWitness.balanced_reading
assert_kernel_only EndocyclicClosureWitness.balanced_trans
assert_kernel_only EndocyclicClosureWitness.branched_through_closure
