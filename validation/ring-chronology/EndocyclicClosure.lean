import TetraStereo.Engine.RingAlkeneAuxiliary
import TetraStereo.Engine.RingAlkeneFaceParity
import TetraStereo.Engine.RingAlkeneLocality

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

namespace OctylReturn

private abbrev Layer := List RawMolecule.CanonicalAtomicEntry
private abbrev compareLayers := RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel

/-- Children of one physical parent in seniority order. The first child
occupies the first slot; unused phantom slots are implicit in the sparse key. -/
def atomicRow (parent : List Nat) (slot : Nat) : List Nat → Layer
  | [] => []
  | z :: rest => (parent ++ [slot],⟨z,1⟩) :: atomicRow parent (slot+1) rest

private theorem compare_atomic_rows (p : List Nat) (i : Nat) (xs ys : List Nat) :
    RawMolecule.compareSparseCanonicalLayer RawMolecule.compareCIPAtomicLabel
      (atomicRow p i xs) (atomicRow p i ys) = List.compareLex compare xs ys := by
  induction xs generalizing ys i with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [atomicRow,RawMolecule.compareSparseCanonicalLayer,List.compareLex,
        RawMolecule.compareSparseCanonicalEntry_samePath]
      have labels : RawMolecule.compareCIPAtomicLabel ⟨x,1⟩ ⟨y,1⟩ = compare x y := by
        simp [RawMolecule.compareCIPAtomicLabel,RawMolecule.CIPAtomicLabel.effectiveDenominator]
      rw [labels]
      cases compare x y <;> first | rfl | exact ih _ _

/-- Every subset of the two physical C1 occurrences and the H attached to
C2. Distinguishing the two copies makes the hypothesis on each explicit. -/
def returnedLabels (closureCopy piCopy hydrogen : Bool) : List Nat :=
  (if closureCopy then [6] else []) ++ (if piCopy then [6] else []) ++
  (if hydrogen then [1] else [])

/-- After matching earlier spheres, *any* retention policy with this child
inventory gives the ring priority exactly if both C1 occurrences survive.
The parent position, earlier tied layers and all later layers are arbitrary. -/
theorem two_copies_decide (p : List Nat) (earlyRing earlyAlkyl lateRing lateAlkyl : List Layer)
    (sameDepth : earlyRing.length = earlyAlkyl.length)
    (tie : compareLayers earlyRing earlyAlkyl = .eq)
    (closureCopy piCopy hydrogen : Bool) :
    compareLayers (earlyRing ++ atomicRow p 0 (returnedLabels closureCopy piCopy hydrogen) :: lateRing)
      (earlyAlkyl ++ atomicRow p 0 [6,1,1] :: lateAlkyl) =
      (if closureCopy && piCopy then .gt else .lt) := by
  unfold compareLayers RawMolecule.compareSparseCanonicalLayers at tie ⊢
  rw [RawMolecule.compareLex_append_of_length_eq _ _ _ _ _ sameDepth, tie]
  simp only [Ordering.eq_then,List.compareLex,compare_atomic_rows]
  cases closureCopy <;> cases piCopy <;> cases hydrogen <;> rfl

private def octyl := mol (closureEntry% "exocyclic-003")
private def singleAxis := RingAlkeneConfiguration.withoutAxisPi octyl 13 7
private def stem := List.replicate 6 0

/-- Cross-check the first seven production layers, the entire decisive
eighth layer of each arm, and the full production comparison. A terminal
branch with only seven layers has no entries at sphere eight. -/
private def measured? (g : RawMolecule) (h : List Nat) := do
  let ring ← armKey? g h 24
  let chain ← armKey? g h 34
  let r := ring.rule1a
  let c := chain.rule1a
  return (compareLayers (r.take 7) (c.take 7),
    (r.getD 7 [], c.getD 7 []), rule1a ring chain)

private def matchesRows (g : RawMolecule) (h : List Nat) (zs : List Nat) (rank : Ordering) : Bool :=
  (measured? g h).any fun (tie,(r,c),full) =>
    tie == .eq && r == atomicRow stem 0 zs && c == atomicRow stem 0 [6,1,1] && full == rank

theorem octyl_eighth_sphere :
    matchesRows octyl [13] [6,6,1] .gt = true ∧
    matchesRows octyl [7,13] [] .lt = true ∧
    matchesRows singleAxis [13] [6,1] .lt = true := by decide +kernel

private def returnNode? (g : RawMolecule) (start : List Nat) :
    Option (RawMolecule.CanonicalNodeProvenance × List (Nat × RawMolecule.CanonicalNodeProvenance)) := do
  let old ← RingChemicalPriority.occurrence? g (start ++ [13,24,28,23,31,0,17])
  let far ← (g.canonicalChildren old).find? (fun (c : RawMolecule.CanonicalBranchNode) => c.atom == 7)
  return (far.provenance,(g.canonicalChildren far).map (fun (c : RawMolecule.CanonicalBranchNode) => (c.atom,c.provenance)))

theorem octyl_copy_origins :
    returnNode? octyl [] = some (.realAtom,[(13,.ringDuplicate 0),(13,.multipleBondDuplicate 7),(42,.realAtom)]) ∧
    returnNode? octyl [7] = some (.ringDuplicate 0,[]) ∧
    returnNode? singleAxis [] = some (.realAtom,[(13,.ringDuplicate 0),(42,.realAtom)]) := by
  decide +kernel

/-- Neutral saturated controls with all hydrogens written. Add a methyl
to the starting carbon in both. At the opposite end cap the free valence
with methyl or H. Only ligand ordering is measured in these molecules. -/
private def appendMethyl (g : RawMolecule) (v : Nat) : RawMolecule :=
  let i := g.atomCount
  { g with
    atoms := g.atoms ++ [.aliphatic .C,.aliphatic .H,.aliphatic .H,.aliphatic .H],
    bonds := g.bonds ++ [⟨v,i,.single⟩,⟨i,i+1,.single⟩,⟨i,i+2,.single⟩,⟨i,i+3,.single⟩]}

private def nearCapped := appendMethyl singleAxis 13
private def carbonCapped := appendMethyl nearCapped 7
private def hydrogenCapped : RawMolecule :=
  { nearCapped with
    atoms := nearCapped.atoms ++ [.aliphatic .H],
    bonds := nearCapped.bonds ++ [⟨7,nearCapped.atomCount,.single⟩]}

theorem controls_admitted : RingAlkeneConfiguration.supported carbonCapped = true ∧
    RingAlkeneConfiguration.supported hydrogenCapped = true ∧
    carbonCapped.bonds.all (fun b => b.kind == .single) = true ∧
    hydrogenCapped.bonds.all (fun b => b.kind == .single) = true := by decide +kernel

/-- Replacing both pi copies by methyl carbons preserves each individual
arm's Rule 1a observations through sphere VIII. Changing the far-end cap
to H ties sphere VIII and makes the octyl arm win at sphere IX. -/
theorem saturated_controls :
    matchesRows carbonCapped [13] [6,6,1] .gt = true ∧
    matchesRows hydrogenCapped [13] [6,1,1] .lt = true ∧
    compareAt? hydrogenCapped 24 34 [13] 8 = some .eq ∧
    compareAt? hydrogenCapped 24 34 [13] 9 = some .lt := by decide +kernel

private def sameArmPrefix (a : Nat) : Bool := (do
  let alkene ← armKey? octyl [13] a
  let saturated ← armKey? carbonCapped [13] a
  return (alkene.rule1a.take 8 == saturated.rule1a.take 8) : Option Bool).getD false

theorem carbon_cap_transfer : sameArmPrefix 24 = true ∧ sameArmPrefix 34 = true := by decide +kernel

end OctylReturn

private def fromOwnEnds (f : Entry) (p q : Nat) :=
  RingAlkeneConfiguration.endpointRootedBond? (mol f) (coords f) p q

theorem own_end_octyl : fromOwnEnds (closureEntry% "exocyclic-003") 13 7 = some .Z := by
  decide +kernel

theorem own_end_decyl : fromOwnEnds (closureEntry% "decyl-0") 35 16 = some .Z := by
  decide +kernel

/-- Constitutionally strict examples take the earlier-rule path through the
occurrence-relative Rule 3 API. The sphere field is empty at both ends. -/
private def earlierRanks (e : Entry) (p q : Nat) (z : AlkeneEZ) :=
  RingAlkeneAuxiliary.stereoFromRaw? (mol e) (coords e) p q == some (.alkene (if z == .Z then .Z else .E)) &&
    (RingAlkeneAuxiliary.fromRaw? (mol e) (coords e) p q).any fun r =>
      r.ez == z && r.left.rule3Sphere.isNone && r.right.rule3Sphere.isNone

#guard earlierRanks (closureEntry% "exocyclic-003") 13 7 .Z
#guard earlierRanks saved 35 16 .Z
#guard earlierRanks (closureEntry% "exocyclic-040") 48 36 .E

namespace CoverReplay
open RingAlkeneLocality (Site Convention)

/-- The two-sheeted cover crossed only at the selected double bond.
Keep the near end and its exterior neighbours in the first sheet. -/
private def liftSite (s : Site) : Site :=
  let n := s.mol.atomCount
  let bonds := [false,true].flatMap fun sheet => s.mol.bonds.map fun b =>
    let lift := fun v =>
      let crossed := b.connects s.near s.far && v == s.far
      v + (if sheet != crossed then n else 0)
    (⟨lift b.source,lift b.target,b.kind⟩ : RawBond)
  ⟨{atoms := s.mol.atoms ++ s.mol.atoms, bonds},s.near,s.far+n,s.ring,s.pendant⟩

/-- Check both fibers, including hydrogens, against the base atom and
the multiset of projected neighbors with their written bond orders. -/
private def isCover (base lifted : Site) : Bool :=
  let n := base.mol.atomCount
  lifted.mol.atomCount == 2*n && (List.range (2*n)).all fun v =>
    let u := v%n
    let adj := fun (m : RawMolecule) (i : Nat) => ((m.writtenNeighbors i).map
      fun j => (j%n,m.bondOrder i j)).mergeSort (fun a b => a.1 ≤ b.1)
    base.mol.atoms[u]? == lifted.mol.atoms[v]? && adj base.mol u == adj lifted.mol v

private def models : List Convention := [.independent,.wholeBond,.firstRoot,.secondRoot,.suppressPi]

private def checkLift (s : Site) (sphere : Nat) (baseOrder : Ordering) : Bool := Id.run do
  let t := liftSite s
  unless isCover s t && RingAlkeneConfiguration.supported t.mol do return false
  let cmp := fun (u : Site) => compareAt? u.mol u.ring u.pendant [u.near]
  return cmp s (sphere-1) == some .eq && cmp t (sphere-1) == some .eq &&
    cmp s sphere == some baseOrder && cmp t sphere == some .gt &&
    models.all fun c => [false,true].all fun first => RingAlkeneLocality.order? c first t == some .gt

private def octylSite : Site := ⟨mol (closureEntry% "exocyclic-003"),13,7,24,34⟩
private def decylSite : Site := ⟨m,35,16,30,38⟩
private def branchedSite : Site := ⟨mol (closureEntry% "exocyclic-040"),48,36,19,37⟩

private def faceReading (e : Entry) (p q : Nat) :=
  RingAlkeneFaceParity.fromRaw? (mol e) (coords e) p q

/-- Swapping the serialization cannot alter a consistency test. Require
the ranking at the base site to survive the lift in both serializations. -/
private def stableModels (s : Site) : List Convention :=
  models.filter fun c => [false,true].all fun first =>
    RingAlkeneLocality.order? c first s == RingAlkeneLocality.order? c first (liftSite s)

-- On these actual graphs the first strict sphere is precisely on the
-- first-return boundary. Beyond it, even the endpoint ranking can reverse.
#guard checkLift octylSite 8 .gt
#guard checkLift decylSite 10 .gt
#guard checkLift branchedSite 9 .lt
#guard stableModels octylSite == [.independent]
#guard stableModels decylSite == [.independent]
#guard RingAlkeneLocality.beforeReturnOrder? octylSite 7 == some .gt
#guard RingAlkeneLocality.beforeReturnOrder? decylSite 9 == some .gt
#guard (RingAlkeneLocality.beforeReturnOrder? branchedSite 8).isNone

private def visibleClosure (s : Site) (sphere : Nat) :=
  RingEndocyclicCoreCut.exposesReturn s.mol (sphere-1) (RawMolecule.canonicalRoot s.near s.ring)

#guard !visibleClosure octylSite 8 && visibleClosure octylSite 9
#guard !visibleClosure decylSite 10 && visibleClosure decylSite 11
#guard !visibleClosure branchedSite 8 && visibleClosure branchedSite 9

private def faceCheck (e : Entry) (p q : Nat) (expected : AlkeneEZ) : Bool := Id.run do
  let some faces := faceReading e p q | return false
  let some rev := faceReading e q p | return false
  return faces == rev && faces.ez == expected && fromOwnEnds e p q == some expected

#guard faceCheck (closureEntry% "exocyclic-003") 13 7 .Z
#guard faceCheck saved 35 16 .Z
#guard faceCheck (closureEntry% "exocyclic-040") 48 36 .E

/-- Replace the far-end H at its saved position by Cl. This uses the
same coordinates as a projection control. Cl > axis carbon > ring CH₂
exercises the middle-rank correction at exactly one end. -/
private def chlorinatedOctyl : Bool := Id.run do
  let e := closureEntry% "exocyclic-003"
  let base := mol e
  let chlorinated := {base with atoms := base.atoms.set 42 (.aliphatic .Cl)}
  let some faces := RingAlkeneFaceParity.fromRaw? chlorinated (coords e) 7 13 | return false
  return faces.left.order.axis == .middle && faces.right.order.axis == .first &&
    faces.ez == .E && RingAlkeneConfiguration.endpointRootedBond? chlorinated (coords e) 7 13 == some .E

#guard chlorinatedOctyl

end CoverReplay

end EndocyclicClosureWitness
assert_kernel_only EndocyclicClosureWitness.decisive_sphere
assert_kernel_only EndocyclicClosureWitness.opposite_endpoint
assert_kernel_only EndocyclicClosureWitness.saved_alternatives
assert_kernel_only EndocyclicClosureWitness.reversed_frame
assert_kernel_only EndocyclicClosureWitness.balanced_reading
assert_kernel_only EndocyclicClosureWitness.balanced_trans
assert_kernel_only EndocyclicClosureWitness.branched_through_closure
assert_kernel_only EndocyclicClosureWitness.OctylReturn.two_copies_decide
assert_kernel_only EndocyclicClosureWitness.OctylReturn.octyl_eighth_sphere
assert_kernel_only EndocyclicClosureWitness.OctylReturn.octyl_copy_origins
assert_kernel_only EndocyclicClosureWitness.OctylReturn.controls_admitted
assert_kernel_only EndocyclicClosureWitness.OctylReturn.saturated_controls
assert_kernel_only EndocyclicClosureWitness.OctylReturn.carbon_cap_transfer
assert_kernel_only EndocyclicClosureWitness.own_end_octyl
assert_kernel_only EndocyclicClosureWitness.own_end_decyl
