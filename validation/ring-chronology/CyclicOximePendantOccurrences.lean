import CyclicOximePendantTransport

namespace CyclicOximePendantOccurrences
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingAlkeneAuxiliary
open CertifiedLocalizedCIPInput LocalizedGenericMarkedRecalculation LocalizedMarkedTerminalGaugeSwap
open private molecule from CycloalkylRelativeControl
open private side? pairing? from TetraStereo.Engine.RingMonoalkeneReport
open TetraStereo.UniversalProof.NativePhysicalChildTransport (mapNode)
open private joint fixture from CyclicOximePendantTransport
open private coreTree? saturatedTreesIn? saturatedArmKey? activeOccurrences from TetraStereo.Engine.RingAlkeneAuxiliary

/-- Reachability includes each terminal ring duplicate produced by the raw
canonical graph expansion. It has no depth parameter. -/
inductive Below (m : RawMolecule) (root : CanonicalBranchNode) : CanonicalBranchNode → Prop
  | start : Below m root root
  | step {a b} : Below m root a → b ∈ m.canonicalChildren a → Below m root b

/-- Child inventories give both directions of the occurrence correspondence.
Each image retains its complete visited-atom history and duplicate provenance. -/
theorem arm_correspondence :
    (∀ v, Below molecule (canonicalRoot 0 1) v →
      Below molecule (canonicalRoot 0 3) (mapNode joint v)) ∧
    (∀ w, Below molecule (canonicalRoot 0 3) w →
      ∃ v, Below molecule (canonicalRoot 0 1) v ∧ mapNode joint v = w) := by
  have ex := CyclicOximePendantTransport.molecule_exchange.1
  have root : mapNode joint (canonicalRoot 0 1) = canonicalRoot 0 3 := rfl
  constructor
  · intro v hv
    induction hv with
    | start => rw [root]; exact .start
    | step _ child ih =>
      exact .step ih ((RingLigandExchange.children ex _).mem_iff.mp (List.mem_map.mpr ⟨_,child,rfl⟩))
  · intro w hw
    induction hw with
    | start => exact ⟨_,.start,root⟩
    | step _ child ih =>
      obtain ⟨v,hv,rfl⟩ := ih
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp ((RingLigandExchange.children ex v).mem_iff.mpr child)
      exact ⟨u,.step hv hu,eq⟩

private def covers (m : RawMolecule) (ok : CanonicalBranchNode → Bool) : Nat → CanonicalBranchNode → Bool
  | 0,n => ok n && (m.canonicalChildren n).isEmpty
  | d+1,n => ok n && (m.canonicalChildren n).all (covers m ok d)

private theorem covers_sound {m ok n} (fuel : Nat) (checked : covers m ok fuel n)
    {v} (below : Below m n v) : ok v := by
  have reach : ∃ d, covers m ok d v = true := by
    induction below with
    | start => exact ⟨_,checked⟩
    | step earlier member ih =>
      obtain ⟨_ | d,pass⟩ := ih
      · have nil := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp pass).2
        simp [nil] at member
      · exact ⟨d,List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2 _ member⟩
  obtain ⟨_ | d,pass⟩ := reach <;> exact (Bool.and_eq_true_iff.mp pass).1

private def paths (arm : Nat) :=
  [[arm,2],[arm,2,6],[arm,2,6,7,8,9],[arm,2,6,11,10,9]]

private def listed (arm : Nat) (n : CanonicalBranchNode) :=
  n.forcedLeaf || decide (RingSharedArmRefusal.Inactive molecule n.atom) || (paths arm).contains n.history.reverse.tail

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem exhaustive (right : Bool) {v} (desc : Below molecule (canonicalRoot 0 (if right then 3 else 1)) v)
    (checked : covers molecule (listed (if right then 3 else 1)) 12 (canonicalRoot 0 (if right then 3 else 1)))
    (live : v.forcedLeaf = false) (active : ¬ RingSharedArmRefusal.Inactive molecule v.atom) :
    v.history.reverse.tail ∈ paths (if right then 3 else 1) := by
  have seen := covers_sound 12 checked desc
  simpa [listed,live,active] using seen

/-- The four priority positions, allowing a constitutional tie group. -/
private def bands (arm : Nat) (path : List Nat) : List (List Nat) :=
  if path == [arm,2] then [[6],[arm],[if arm == 1 then 3 else 1],[15]]
  else if path == [arm,2,6] then [[2],[7,11],[19]]
  else if path == [arm,2,6,7,8,9] then [[8],[10],[12],[24]]
  else if path == [arm,2,6,11,10,9] then [[10],[8],[12],[24]]
  else []

/-- Verify every physical ray exactly once and compare every cell of the
four-by-four matrix using complete constitutional keys. A failed construction
or an incomplete comparison cannot stand for equality. -/
def agrees (rays : List DonorRay) (tiers : List (List Nat)) : Bool :=
  decide (tiers.flatten.Perm (rays.map (·.atom))) && tiers.flatten.Nodup &&
    rays.all fun a => rays.all fun b =>
      let rank := fun s => tiers.findIdx (·.contains s)
      compareCanonicalBranchKeys? a.key b.key == some (compare (rank b.atom) (rank a.atom))

private def validate? (m : RawMolecule) (root : Nat) (path : List Nat)
    (tiers : List (List Nat)) (view : CanonicalSourceTree) : Option Unit := do
  let rays ← donorRays? m root path view
  guard (agrees rays tiers)

/-- A positive check entails the complete comparison matrix in every
allowed copy projection, including every tie within one tier. -/
theorem consensus {m root path core tiers tree}
    (pass : RingCoreCopies.projectionConsensus? core tree (validate? m root path tiers) = some ()) :
    ∀ chosen, chosen.Sublist core → ∃ rays, donorRays? m root path
      (RingCoreCopies.project (RingCoreCopies.joins core) (RingCoreCopies.joins chosen) tree) = some rays ∧
      agrees rays tiers = true := by
  intro chosen sub
  have h := (RingCoreCopies.projectionConsensus_iff ..).mp pass chosen sub
  obtain ⟨r,hr,yes⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨r,hr,?_⟩
  by_contra no
  simp [no,guard] at yes

/-- Compare the two distal occurrences reached through the tied directions.
A unique R selects its own direction. Missing or nonopposite distal hands
supply no reading. The main donor has already outranked both ring rays. -/
private def resolve? (g : Geometry) (a b : RS) : Option RS :=
  if a == b then none
  else readback? g (if a == .R then [2,7,11,19] else [2,11,7,19])

private def entry? (g : Geometry) : Option RS := do
  resolve? g (← readback? g [8,10,12,24]) (← readback? g [10,8,12,24])

/-- The two distinct distal histories in the source tree select a unique
attachment ordering whenever the distal determinant is nonzero. -/
theorem entry_selection (g : Geometry) :
    entry? g = (readback? g [8,10,12,24]).bind fun h =>
      if h == .R then readback? g [2,7,11,19] else (readback? g [2,7,11,19]).map RS.swap := by
  unfold entry?
  rw [readback_swap12 g 8 10 12 24]
  rcases readback? g [8,10,12,24] with _|⟨_|_⟩ <;> first | rfl | exact readback_swap23 g 2 7 11 19

private def label (g : Geometry) (arm : Nat) (path : List Nat) : Option (Option RingNestedActivePair.Labels) :=
  if path == [arm,2,6] then
    (entry? g).map fun h =>
      let d := LocalizedTetrahedralRSPseudoDescriptor.pseudoasymmetric (pseudoRSOfRS h)
      some (d,d)
  else if path ∈ paths arm then
    CyclicOximePendantTransport.publish g (some (.upper (bands arm path).flatten))
  else some none

/-- The rank table now specifies the contribution on each actual donor path.
The joint permutation pairs the two distal visits in the opposite order.
The proximal reading is shared even for missing or coplanar coordinates. -/
theorem matched_labels (g : Geometry) {path} (mem : path ∈ paths 1) :
    label g 3 (path.map joint) = (label g 1 path).map (Option.map RingOppositeDonorArms.flip) := by
  simp only [paths,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · change CyclicOximePendantTransport.publish g (some (.upper [6,3,1,15])) = _
    change ((readback? g [6,3,1,15]).map _).map some = (((readback? g [6,1,3,15]).map _).map some).map _
    rw [readback_swap23 g 6 1 3 15]
    rcases readback? g [6,1,3,15] with _|⟨_|_⟩ <;> rfl
  · change ((entry? g).map _) = ((entry? g).map _).map _
    rcases entry? g with _|⟨_|_⟩ <;> rfl
  · change ((readback? g [10,8,12,24]).map _).map some = (((readback? g [8,10,12,24]).map _).map some).map _
    rw [readback_swap12 g 8 10 12 24]
    rcases readback? g [8,10,12,24] with _|⟨_|_⟩ <;> rfl
  · change ((readback? g [8,10,12,24]).map _).map some = (((readback? g [10,8,12,24]).map _).map some).map _
    rw [readback_swap12 g 8 10 12 24]
    rcases readback? g [8,10,12,24] with _|⟨_|_⟩ <;> rfl

private theorem paths_image (path : List Nat) : path.map joint ∈ paths 3 ↔ path ∈ paths 1 := by
  have table : ((paths 1).map (List.map joint)).Perm (paths 3) := by decide
  rw [← table.mem_iff]
  exact List.mem_map_of_injective (List.map_injective_iff.mpr joint.injective)

private def publication (g : Geometry) (arm : Nat) (n : CanonicalBranchNode) :=
  if n.forcedLeaf then some none else label g arm n.history.reverse.tail

/-- Every visited cursor has the matching publication, including known absence
at a duplicate. This raw-tree result does not quantify over a saturated input. -/
theorem publications (g : Geometry) (n : CanonicalBranchNode) :
    publication g 3 (mapNode joint n) =
      (publication g 1 n).map (Option.map RingOppositeDonorArms.flip) := by
  have hist : (mapNode joint n).history.reverse.tail = n.history.reverse.tail.map joint := by
    simp [mapNode,List.map_reverse]
  unfold publication
  rw [hist]
  change (if n.forcedLeaf then _ else _) = _
  cases leaf : n.forcedLeaf
  · simp only [Bool.false_eq_true,if_false]
    by_cases yes : n.history.reverse.tail ∈ paths 1
    · exact matched_labels g yes
    · have other := (paths_image _).not.mpr yes
      have skip (arm) (path : List Nat) (absent : path ∉ paths arm) : label g arm path = some none := by
        have ne : path ≠ [arm,2,6] := fun eq => absent (by simp [eq,paths])
        simp [label,ne,absent]
      rw [skip _ _ yes,skip _ _ other]
      rfl
  · rfl

private def hasDouble (s : SemanticMolecule) : Bool :=
  if h : 4 < s.atomCount then s.toLocalizedMoleculeGraph.bond ⟨0,by omega⟩ ⟨4,h⟩ == 2 else false

/-- The existing native full-path Rule 4b theorem takes a single-bond input.
No such input can carry this raw oxime with its imine bond intact. -/
theorem no_single_bond_input (i : LocalizedChemicalRing.Input) : i.molecule ≠ molecule := by
  intro eq
  have obs : molecule.toSemanticMolecule?.any hasDouble = true := by decide
  rw [← eq,i.agreement.1,Option.any_some] at obs
  unfold hasDouble at obs
  split at obs
  next h =>
    have dbl : i.certified.moleculeGraph.bond ⟨0,by omega⟩ ⟨4,h⟩ = 2 := beq_iff_eq.mp obs
    have one := i.single ⟨0,by omega⟩ ⟨4,h⟩ (show 0 < _ by rw [dbl]; decide)
    exact (by decide : (2 : Nat) ≠ 1) (dbl.symm.trans one)
  next => contradiction

private def checkArm (tree : CanonicalSourceTree) (arm : Nat) : Option Nat := do
  let key ← RingMonoalkeneReport.key? molecule 0 arm
  let seen := (activeOccurrences molecule key).map fun e => e.2.history.reverse.tail
  guard (decide (seen.Perm (paths arm)))
  guard (covers molecule (listed arm) 12 (canonicalRoot 0 arm))
  for path in seen do
    RingCoreCopies.projectionConsensus? [(0,4)] tree (validate? molecule 0 path (bands arm path))
  return key.sourceNodes.flatten.length

/-- Each independent hand supplies both observed orders of its own four
ligands. Unrelated requests stay unresolved, so a successful full-tree
comparison cannot silently depend on another frame. -/
private def hands (d n f : RS) (row : List Nat) : Option RS :=
  if row = [6,1,3,15] then some d else if row = [6,3,1,15] then some d.swap
  else if row = [2,7,11,19] then some n else if row = [2,11,7,19] then some n.swap
  else if row = [8,10,12,24] then some f else if row = [10,8,12,24] then some f.swap
  else none

private theorem realizes {g : Geometry} {d n f : RS}
    (hd : readback? g [6,1,3,15] = some d) (hn : readback? g [2,7,11,19] = some n)
    (hf : readback? g [8,10,12,24] = some f) :
    ∀ row h, hands d n f row = some h → readback? g row = some h := by
  intro row h seen
  unfold hands at seen
  split_ifs at seen with a b c e j k <;>
    simp_all [readback_swap23 g 6 1 3 15,readback_swap23 g 2 7 11 19,readback_swap12 g 8 10 12 24]

private def result (d : RS) : RingRetainedStereoDecision.Result :=
  ⟨some .fixedPair,if d == .R then 2 else -2⟩

/-- Enumerate the entire hand domain, independently of whether each tuple
has a measured geometry. The result entails the real geometry comparison. -/
private def table (pair : ForkTrees) : Bool :=
  [RS.R,.S].all fun d => [RS.R,.S].all fun n => [RS.R,.S].all fun f =>
    RingAlkeneDonors.compareHands? (molecule.atomCount+2) pair.left pair.right (hands d n f) == some (result d)

theorem every_geometry {pair : ForkTrees} (checked : table pair) (g : Geometry) {d n f}
    (hd : readback? g [6,1,3,15] = some d) (hn : readback? g [2,7,11,19] = some n)
    (hf : readback? g [8,10,12,24] = some f) :
    RingAlkeneDonors.compareTrees? (molecule.atomCount+2) pair.left pair.right g = some (result d) := by
  have mem (h : RS) : h ∈ [RS.R,.S] := by cases h <;> simp
  have pick := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked d (mem d)) n (mem n)) f (mem f)
  exact RingAlkeneDonors.compareHands_realized g (realizes hd hn hf) (beq_iff_eq.mp pick)

private def bondReading? (pair : ForkTrees) (g : Geometry) : Option SequenceDoubleBondDescriptor := do
  let k ← RingAlkeneDonors.compareTrees? (molecule.atomCount+2) pair.left pair.right g
  guard (k.rule == some .fixedPair && (k.score == 2 || k.score == -2))
  let x ← side? g 0 4 pair.first 5
  let y ← side? g 0 4 pair.second 5
  let besideFirst ← pairing? x (-x) y (-y)
  return if (k.score == 2) == besideFirst then .seqCis else .seqTrans

private def oximeGeometry (face besideFirst : Bool) : Geometry := fun i =>
  match i with
  | 0 => some ⟨7,0,0⟩
  | 4 => some ⟨9,0,0⟩
  | 5 => some ⟨10,if besideFirst then 1 else -1,0⟩
  | _ => fixture face i

#eval show IO Unit from do
  let some tree := coreTree? molecule 0 [(0,4)] | throw (IO.userError "missing root")
  for arm in [1,3] do
    let some total := checkArm tree arm | throw (IO.userError s!"failed constitutional schedule on arm {arm}")
    IO.println s!"arm {arm}: {total} occurrences, four active histories, all four priority matrices verified under both copy choices"
  let some left := saturatedArmKey? molecule 0 1 | throw (IO.userError "left arm is unsaturated")
  let some right := saturatedArmKey? molecule 0 3 | throw (IO.userError "right arm is unsaturated")
  unless compareCanonicalBranchKeys? left right == some .eq do throw (IO.userError "untied arms")
  let some pair := RingCoreCopies.projectionConsensus? [(0,4)] tree (saturatedTreesIn? molecule 0 1 3) |
    throw (IO.userError "donor tree disagreement between imine projections")
  unless table pair do throw (IO.userError "a local hand combination changed the predicted first decision")
  IO.println "Full molecular donor-tree comparison: Rule 5 in all eight hand combinations; the first donor sets the sign."
  for face in [false,true] do
    let g := fixture face
    let some h := entry? g | throw (IO.userError "distal pair unresolved")
    unless h == (if face then RS.S else RS.R) do throw (IO.userError "pendant face reading disagrees")
    for reflect in [false,true] do
      let geom := if reflect then mirror g else g
      let some d := readback? geom [6,1,3,15] | throw (IO.userError "flat main donor")
      unless RingAlkeneDonors.compareTrees? (molecule.atomCount+2) pair.left pair.right geom == some (result d) do
        throw (IO.userError "coordinate comparison disagrees with table")
      for besideFirst in [false,true] do
        let posed := oximeGeometry face besideFirst
        let posed := if reflect then mirror posed else posed
        let want := if (d == .R) == besideFirst then SequenceDoubleBondDescriptor.seqCis else .seqTrans
        unless bondReading? pair posed == some want do throw (IO.userError "oxime bond reading mismatch")
    IO.println s!"sameFace={face} resolved attachment sense={repr h}, full comparison verified on both reflections"
  IO.println "Eight coordinate-derived C=N readings passed across both pendant faces, both OH sides, and reflection."
  let flat := fun i => if i == 5 then some ⟨10,0,0⟩ else oximeGeometry true true i
  unless (bondReading? pair flat).isNone do throw (IO.userError "collinear OH received a descriptor")
  unless (entry? (fun _ => none)).isNone && (resolve? (fixture true) .R .R).isNone do
    throw (IO.userError "invalid distal pair accepted")

end CyclicOximePendantOccurrences
assert_kernel_only CyclicOximePendantOccurrences.arm_correspondence
assert_kernel_only CyclicOximePendantOccurrences.exhaustive
assert_kernel_only CyclicOximePendantOccurrences.consensus
assert_kernel_only CyclicOximePendantOccurrences.entry_selection
assert_kernel_only CyclicOximePendantOccurrences.matched_labels
assert_kernel_only CyclicOximePendantOccurrences.publications
assert_kernel_only CyclicOximePendantOccurrences.no_single_bond_input
assert_kernel_only CyclicOximePendantOccurrences.every_geometry
