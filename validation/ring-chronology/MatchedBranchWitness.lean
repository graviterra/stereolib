import TetraStereo.Engine.RingMonoalkeneReport

/-! A molecular counterexample to determining an exocyclic bond descriptor
from constitution and the coordinates of the ring and double bond alone. -/

namespace MatchedBranchWitness
open TetraStereo.OneCenter TetraStereo.Engine.RingMonoalkeneReport.Exocyclic

private abbrev Entry := List String × List (List Nat) × List (List Int)

-- Elaboration quotes only the fixture's input data. The kernel computes the
-- molecular report independently. No toolkit labels occur in the input.
private structure Fixture where
  atoms : List String
  bonds : List (List Nat)
  points : List (List Int)
  deriving Lean.FromJson

private def quoteCarbonFixtures (source : String) (count : Nat) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let mut data : Array Entry := #[]
  for line in source.splitOn "\n" do
    unless line.isEmpty do
      match Lean.Json.parse line >>= Lean.fromJson? (α := Fixture) with
      | .error msg => throwError "{msg}"
      | .ok f =>
        unless f.atoms.all (fun x => x == "C" || x == "H") &&
          f.bonds.all (fun b => b.length == 3 && (b[2]? == some 1 || b[2]? == some 2)) &&
          f.points.length == f.atoms.length && f.points.all (fun p => p.length == 3) do
          throwError "unexpected matched-branch input"
        data := data.push (f.atoms,f.bonds,f.points)
  unless data.size == count do throwError "expected {count} geometries"
  return Lean.toExpr data.toList

elab "matchedBranchData" : term =>
  quoteCarbonFixtures (include_str "random-rings/branched/twins/cases.jsonl") 4

private def entries : List Entry := matchedBranchData

private def molecule (e : Entry) : RawMolecule where
  atoms := e.1.map fun x => AtomSpec.aliphatic (if x == "C" then .C else .H)
  bonds := e.2.1.map fun b => ⟨b[0]!,b[1]!,if b[2]! == 2 then .double else .single⟩

private def geometry (e : Entry) : SpatialConfiguration :=
  ⟨e.2.2.map fun p => ⟨((p[0]! : Int) : ℚ)/10000,((p[1]! : Int) : ℚ)/10000,((p[2]! : Int) : ℚ)/10000⟩⟩

/-- All ring and alkene atoms, their directly attached ligands, and the
hydrogens on the methyl terminus. IDs are the fixture's zero-based indices. -/
def localCoordinates (g : SpatialConfiguration) : List (Option CartesianPoint3) :=
  [12,30,41,36,37,34,11,5,13,22,32,15,1,25,27,20].map fun i => g.positions[i]?

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private def mol := molecule entries[0]!
private def geom (i : Nat) := geometry entries[i]!

theorem common_graph :
    (entries.map molecule).all (· == mol) = true := by
  decide +kernel

theorem common_local_coordinates :
    [1,2,3].all (fun i => localCoordinates (geom i) == localCoordinates (geom 0)) = true := by
  decide +kernel

theorem four_bond_readings :
    [0,1,2,3].map (fun i => bond? mol (geom i)) =
    [some (.alkene .E),some (.enantiomorphicDoubleBond .seqTrans),
     some (.enantiomorphicDoubleBond .seqTrans),some (.alkene .Z)] := by decide +kernel

theorem four_fork_readings :
    [0,1,2,3].map (fun i => TetraStereo.Engine.RingMonoalkeneReport.combined? mol (geom i) [11]) =
    [some [(11,none)],some [(11,some (.pseudoasymmetric .r,.pseudoasymmetric .r))],
     some [(11,some (.pseudoasymmetric .s,.pseudoasymmetric .s))],some [(11,none)]] := by
  decide +kernel

/-- No classifier which sees the graph and just these coordinates can agree
with the public bond endpoint on every geometry of this one molecule. -/
theorem no_ring_local_classifier :
    ¬ ∃ classify : RawMolecule → List (Option CartesianPoint3) → Option StereoOutcome,
      ∀ g, classify mol (localCoordinates g) = bond? mol g := by
  rintro ⟨classify,agrees⟩
  have same : localCoordinates (geom 3) = localCoordinates (geom 0) :=
    beq_iff_eq.mp (List.all_eq_true.mp common_local_coordinates 3 (by decide))
  have equal := congrArg (classify mol) same.symm
  rw [agrees,agrees] at equal
  have first := congrArg List.head? four_bond_readings
  have last := congrArg List.getLast? four_bond_readings
  simp only [List.map_cons,List.map_nil,List.head?_cons,List.getLast?_cons_cons,
    List.getLast?_singleton,Option.some.injEq] at first last
  simp [first,last] at equal

namespace CyclicSideGroups
open TetraStereo.Engine
open RingCyclicPendant

elab "cyclicSideGroupData" : term =>
  quoteCarbonFixtures (include_str "random-rings/branched/cyclic-sidegroups/cases.jsonl") 2

private def cases : List Entry := cyclicSideGroupData
private def raw (i : Nat) := molecule cases[i]!
private def coords (i : Nat) := geometry cases[i]!

/-- Check the compressed profiles and, independently, the general rerooted
atomic-number tree sorter at the decisive depth on BOTH traversals of each ring. -/
private def pathCheck (i n other entered forkH : Nat) (path : List Nat) :=
  verifiedPath (raw i) path 42 other entered 1 n &&
    RingChemicalPriority.atomicOrder? (raw i) path (n+2) == some [42,other,entered,forkH]

private theorem path16via38 : pathCheck 0 1 17 2 18 [16,38,2,35] = true := by decide +kernel
private theorem path16via10 : pathCheck 0 1 17 2 18 [16,10,2,35] = true := by decide +kernel
private theorem path29via41 : pathCheck 0 1 2 17 18 [29,41,17,35] = true := by decide +kernel
private theorem path29via36 : pathCheck 0 1 2 17 18 [29,36,17,35] = true := by decide +kernel
private theorem path26via21 : pathCheck 1 2 33 34 35 [26,21,55,34,32] = true := by decide +kernel
private theorem path26via56 : pathCheck 1 2 33 34 35 [26,56,22,34,32] = true := by decide +kernel
private theorem path48via18 : pathCheck 1 2 34 33 35 [48,18,15,33,32] = true := by decide +kernel
private theorem path48via6 : pathCheck 1 2 34 33 35 [48,6,51,33,32] = true := by decide +kernel

theorem actual_fork_priorities :
    [[16,38,2,35],[16,10,2,35]].all (pathCheck 0 1 17 2 18) = true ∧
    [[29,41,17,35],[29,36,17,35]].all (pathCheck 0 1 2 17 18) = true ∧
    [[26,21,55,34,32],[26,56,22,34,32]].all (pathCheck 1 2 33 34 35) = true ∧
    [[48,18,15,33,32],[48,6,51,33,32]].all (pathCheck 1 2 34 33 35) = true := by
  simp [path16via38,path16via10,path29via41,path29via36,path26via21,path26via56,path48via18,path48via6]

-- Name the graph-only intermediates so each retained path is reduced once.
open private sidePaths? SidePaths cyclicSide? cyclicFork? markedEnd? MarkedEnd
  markedFrame? MarkedFrame MarkedFrame.left MarkedFrame.right MarkedFrame.p MarkedFrame.q
  MarkedEnd.reference? SidePaths.mk MarkedFrame.mk MarkedEnd.cyclic MarkedEnd.plain from TetraStereo.Engine.RingMonoalkeneReport

private def side2 : SideRing := ⟨2,16,38,10,38,10,40,15,1⟩
private theorem sideRead2 : cyclicSide? (raw 0) 42 35 2 17 1 = some (side2,1) := by
  have shape : sidePaths? (raw 0) 35 2 = some (SidePaths.mk side2 1 [16,38,2,35] [16,10,2,35]) := rfl
  have a : verifiedPath (raw 0) [16,38,2,35] 42 17 2 1 1 = true :=
    (Bool.and_eq_true_iff.mp path16via38).1
  have b : verifiedPath (raw 0) [16,10,2,35] 42 17 2 1 1 = true :=
    (Bool.and_eq_true_iff.mp path16via10).1
  simp [cyclicSide?,shape,a,b]

private def side17 : SideRing := ⟨17,29,41,36,41,36,9,12,3⟩
private theorem sideRead17 : cyclicSide? (raw 0) 42 35 17 2 1 = some (side17,1) := by
  have shape : sidePaths? (raw 0) 35 17 = some (SidePaths.mk side17 1 [29,41,17,35] [29,36,17,35]) := rfl
  have a : verifiedPath (raw 0) [29,41,17,35] 42 2 17 1 1 = true :=
    (Bool.and_eq_true_iff.mp path29via41).1
  have b : verifiedPath (raw 0) [29,36,17,35] 42 2 17 1 1 = true :=
    (Bool.and_eq_true_iff.mp path29via36).1
  simp [cyclicSide?,shape,a,b]

private def fork0 : Fork := ⟨35,42,18,side2,side17⟩
private def face0 : RingFace := ⟨42,37,11,37,11,35,30,false,false⟩
private def frame0 : MarkedFrame := MarkedFrame.mk 43 27 (MarkedEnd.plain (.alkyl 14 6)) (MarkedEnd.cyclic face0 fork0)

private theorem frameRead0 : markedFrame? (raw 0) = some frame0 := by
  have forkRead : cyclicFork? (raw 0) 42 35 1 = some fork0 := by
    unfold cyclicFork?
    change (do
      let (a,n) ← cyclicSide? (raw 0) 42 35 2 17 1
      let (b,n') ← cyclicSide? (raw 0) 42 35 17 2 1
      guard (n == n')
      return Fork.mk 35 42 18 a b) = _
    rw [sideRead2,sideRead17]
    rfl
  have main : markedEnd? (raw 0) 43 27 = some (MarkedEnd.cyclic face0 fork0) := by
    change ((cyclicFork? (raw 0) 42 35 1).bind fun t => some (MarkedEnd.cyclic face0 t)) = _
    rw [forkRead]
    rfl
  have far : markedEnd? (raw 0) 27 43 = some (MarkedEnd.plain (.alkyl 14 6)) := rfl
  have db : (raw 0).bonds.filter (fun b => b.kind == ParsedBondKind.double) =
      [⟨43,27,.double⟩] := rfl
  simp [markedFrame?,db,far,main,frame0]

private def side34 : SideRing := ⟨34,26,55,22,21,56,7,19,31⟩
private theorem sideRead34 : cyclicSide? (raw 1) 42 32 34 33 1 = some (side34,2) := by
  have shape : sidePaths? (raw 1) 32 34 = some (SidePaths.mk side34 2 [26,21,55,34,32] [26,56,22,34,32]) := rfl
  have a : verifiedPath (raw 1) [26,21,55,34,32] 42 33 34 1 2 = true :=
    (Bool.and_eq_true_iff.mp path26via21).1
  have b : verifiedPath (raw 1) [26,56,22,34,32] 42 33 34 1 2 = true :=
    (Bool.and_eq_true_iff.mp path26via56).1
  simp [cyclicSide?,shape,a,b]

private def side33 : SideRing := ⟨33,48,15,51,18,6,36,4,25⟩
private theorem sideRead33 : cyclicSide? (raw 1) 42 32 33 34 1 = some (side33,2) := by
  have shape : sidePaths? (raw 1) 32 33 = some (SidePaths.mk side33 2 [48,18,15,33,32] [48,6,51,33,32]) := rfl
  have a : verifiedPath (raw 1) [48,18,15,33,32] 42 34 33 1 2 = true :=
    (Bool.and_eq_true_iff.mp path48via18).1
  have b : verifiedPath (raw 1) [48,6,51,33,32] 42 34 33 1 2 = true :=
    (Bool.and_eq_true_iff.mp path48via6).1
  simp [cyclicSide?,shape,a,b]

private def fork1 : Fork := ⟨32,42,35,side34,side33⟩
private def face1 : RingFace := ⟨42,0,49,0,49,32,29,false,false⟩
private def frame1 : MarkedFrame := MarkedFrame.mk 8 37 (MarkedEnd.plain (.alkyl 43 5)) (MarkedEnd.cyclic face1 fork1)

private theorem frameRead1 : markedFrame? (raw 1) = some frame1 := by
  have forkRead : cyclicFork? (raw 1) 42 32 1 = some fork1 := by
    unfold cyclicFork?
    change (do
      let (a,n) ← cyclicSide? (raw 1) 42 32 34 33 1
      let (b,n') ← cyclicSide? (raw 1) 42 32 33 34 1
      guard (n == n')
      return Fork.mk 32 42 35 a b) = _
    rw [sideRead34,sideRead33]
    rfl
  have main : markedEnd? (raw 1) 8 37 = some (MarkedEnd.cyclic face1 fork1) := by
    change ((cyclicFork? (raw 1) 42 32 1).bind fun t => some (MarkedEnd.cyclic face1 t)) = _
    rw [forkRead]
    rfl
  have far : markedEnd? (raw 1) 37 8 = some (MarkedEnd.plain (.alkyl 43 5)) := rfl
  have db : (raw 1).bonds.filter (fun b => b.kind == ParsedBondKind.double) =
      [⟨8,37,.double⟩] := rfl
  simp [markedFrame?,db,far,main,frame1]

private def observed (i : Nat) : LocalizedGenericMarkedRecalculation.Geometry :=
  fun n => (coords i).positions[n]?

/-- Rule 4c on the actual coordinates. The graph checks above identify
the attachment and both physical arms of each side ring. -/
theorem attachment_orders :
    fork0.order? (observed 0) = some (17,2) ∧
    fork1.order? (observed 1) = some (34,33) := by
  constructor <;> decide +kernel

private def frameReading? (f : MarkedFrame) (g : LocalizedGenericMarkedRecalculation.Geometry) :=
  do frameOutcome? g (MarkedFrame.p f) (MarkedFrame.q f)
       (← MarkedEnd.reference? g false (MarkedFrame.left f)) (← MarkedEnd.reference? g false (MarkedFrame.right f))

/-- The two molecular frames obtained by following the actual ring closures
yield these bond descriptors on the saved coordinates. -/
theorem molecular_bonds :
    ((markedFrame? (raw 0)).bind fun f => frameReading? f (observed 0)) = some (.alkene .Z) ∧
    ((markedFrame? (raw 1)).bind fun f => frameReading? f (observed 1)) = some (.alkene .E) := by
  rw [frameRead0,frameRead1]
  constructor <;> decide +kernel

/-- The geometry on which the native RDKit reader leaves the fork untagged.
Compute its two distal hands from the retained graph, including its verified
ring closures. Atom numbers are zero based. -/
elab "attachmentTieData" : term =>
  quoteCarbonFixtures (include_str "random-rings/branched/attachment-ties/cases.jsonl") 12

private def tieSample : Entry := (attachmentTieData : List Entry)[8]!
private def tieGeometry : LocalizedGenericMarkedRecalculation.Geometry :=
  fun i => (geometry tieSample).positions[i]?

private def tieFork : Fork :=
  ⟨34,13,42,⟨17,23,20,41,20,41,28,31,11⟩,⟨18,2,39,36,39,36,19,38,5⟩⟩

private theorem tieForkFromGraph :
    cyclicFork? (molecule tieSample) 13 34 1 = some tieFork := by rfl

theorem seed68570 :
    ((cyclicFork? (molecule tieSample) 13 34 1).map fun f =>
      (f.ranking? tieGeometry, f.left.distal, f.distalHand? tieGeometry f.left f.right,
       f.right.distal, f.distalHand? tieGeometry f.right f.left)) =
      some (some none,23,some .R,2,some .S) := by
  rw [tieForkFromGraph]
  decide +kernel

elab "sizeCrossingData" : term =>
  quoteCarbonFixtures (include_str "random-rings/branched/ring-size-crossings/witnesses.jsonl") 3

private def crossing : Entry := (sizeCrossingData : List Entry)[1]!
private def crossingMol := molecule crossing
private def crossingGeom : LocalizedGenericMarkedRecalculation.Geometry :=
  fun i => (geometry crossing).positions[i]?

/-- A second representation of the axis-core prefix. Counting the single
physical axis adjacency at either endpoint also gives two carbon children
at the real returning head. Only the first differing sphere is needed. -/
private def crossingAxis : RawMolecule := { crossingMol with
  bonds := crossingMol.bonds.map fun b =>
    if b.kind == .double then {b with kind := .single} else b }

theorem crossing_tree_orders :
    RingChemicalPriority.atomicOrder? crossingMol [40] 3 = some [39,7,46,28] ∧
    [[43,5,39,40],[43,8,39,40]].all (fun path =>
      RingChemicalPriority.atomicOrder? crossingAxis path 3 == some [7,39,46,28]) = true := by
  constructor <;> decide +kernel

open private mixedFork? ForkFrames.physical ForkFrames.bond from TetraStereo.Engine.RingMonoalkeneReport

private def crossingFace : RingFace := ⟨39,5,8,5,8,40,22,false,false⟩
private def markIds (p : PendantMark) := [p.first,p.second,p.third,p.fourth]

/-- The production molecular recognizer returns a different fork order at
the double bond. Check both geometric hands and show the descriptor that
would result from substituting the physical fork frame at the bond. -/
theorem crossing_changes_bond :
    (do
      let (_,frames) ← mixedFork? crossingMol 43 42 crossingFace 40 1
      let original := ForkFrames.physical frames
      let atBond := ForkFrames.bond frames
      let bond := fun mark => do
        let r ← markedReference? crossingGeom crossingFace mark
        frameOutcome? crossingGeom 43 42 r (.alkyl 48 4)
      return (markIds original,markIds atBond,
        ← LocalizedGenericMarkedRecalculation.readback? crossingGeom (markIds original),
        ← LocalizedGenericMarkedRecalculation.readback? crossingGeom (markIds atBond),
        ← bond original, ← bond atBond)) =
      some ([39,7,46,28],[7,39,46,28],RS.R,RS.S,.alkene .Z,.alkene .E) := by
  decide +kernel

open private faceSkeleton? carbons hydrogens from TetraStereo.Engine.RingMonoalkeneReport

/-- Read the two physical hands and the bond from a saved graph and coordinate
table. Only the identity and orientation of the double-bond axis are supplied. -/
private def threeReadings (i head partner : Nat) : Option (RS × RS × StereoOutcome) := do
  let e := (sizeCrossingData : List Entry)[i]!
  let m := molecule e
  let g : LocalizedGenericMarkedRecalculation.Geometry := fun n => (geometry e).positions[n]?
  guard (m.bondOrder head partner == 2)
  let (face,k) ← faceSkeleton? m head partner
  let (_,frames) ← mixedFork? m head partner face face.alkyl k
  let [c] := (carbons m partner).erase head | none
  let [h] := hydrogens m partner | none
  let far := FarEnd.alkyl c h
  let ref ← markedReference? g face (ForkFrames.bond frames)
  return (← hand? g head partner face far,
    ← LocalizedGenericMarkedRecalculation.readback? g (markIds (ForkFrames.physical frames)),
    ← frameOutcome? g head partner ref far)

theorem same_hands_different_bonds :
    threeReadings 1 43 42 = some (.R,.R,.alkene .E) ∧
    threeReadings 2 32 52 = some (.R,.R,.alkene .Z) := by
  constructor <;> decide +kernel

/-- The two physical descriptors alone cannot determine the double-bond
descriptor for these molecular frames, even when both side rings are unequal. -/
theorem no_physical_hand_pair_classifier :
    ¬ ∃ classify : RS → RS → StereoOutcome,
      ∀ i head partner a f b, threeReadings i head partner = some (a,f,b) → classify a f = b := by
  rintro ⟨classify,agrees⟩
  have e := agrees 1 43 42 _ _ _ same_hands_different_bonds.1
  have z := agrees 2 32 52 _ _ _ same_hands_different_bonds.2
  rw [e] at z
  cases z

end CyclicSideGroups
/-! In the second paired-attachment witness the senior auxiliary arm is the
physical S centre. The first witness has two like hands and closes without a
bond descriptor. All atom IDs refer to the saved, renumbered graph. -/
namespace PairedAttachments
open TetraStereo.Engine

elab "pairedAttachmentData" : term => do
  let raw := include_str "random-rings/axis-priorities/cases.jsonl"
  let rows := (raw.splitOn "\n").filter fun line =>
    line.contains "\"name\":\"challenge-exocyclic-003\"" ||
      line.contains "\"name\":\"challenge-exocyclic-005\""
  quoteCarbonFixtures (String.intercalate "\n" rows) 2

private def records : List Entry := pairedAttachmentData

theorem two_saved_bonds :
    (records.map fun e => bond? (molecule e) (geometry e)) =
      [some (.refused .notStereogenic),some (.enantiomorphicDoubleBond .seqTrans)] := by
  decide +kernel

private def second := records[1]!

theorem senior_auxiliary_is_physical_S :
    (do
      let pair ← RingPairedAxis.pair? (molecule second) 25 0
      let some left ← pair.selection? (fun n => (geometry second).positions[n]?) | none
      return if left then pair.a else pair.b) = some 1 ∧
    RingMonoalkeneReport.row? (molecule second) (geometry second) 1 =
      some (1,some (.chiral .S,.chiral .R)) := by
  decide +kernel

end PairedAttachments
end MatchedBranchWitness
assert_kernel_only MatchedBranchWitness.common_graph
assert_kernel_only MatchedBranchWitness.common_local_coordinates
assert_kernel_only MatchedBranchWitness.four_bond_readings
assert_kernel_only MatchedBranchWitness.four_fork_readings
assert_kernel_only MatchedBranchWitness.no_ring_local_classifier
assert_kernel_only MatchedBranchWitness.CyclicSideGroups.actual_fork_priorities
assert_kernel_only MatchedBranchWitness.CyclicSideGroups.attachment_orders
assert_kernel_only MatchedBranchWitness.CyclicSideGroups.molecular_bonds
assert_kernel_only MatchedBranchWitness.CyclicSideGroups.seed68570
assert_kernel_only MatchedBranchWitness.CyclicSideGroups.crossing_tree_orders
assert_kernel_only MatchedBranchWitness.CyclicSideGroups.crossing_changes_bond
assert_kernel_only MatchedBranchWitness.CyclicSideGroups.no_physical_hand_pair_classifier

assert_kernel_only MatchedBranchWitness.PairedAttachments.two_saved_bonds
assert_kernel_only MatchedBranchWitness.PairedAttachments.senior_auxiliary_is_physical_S
