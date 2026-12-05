import TetraStereo.Engine.RingDonorDemand

/-! Evaluate nested tetrahedral donors on one fixed occurrence tree.
Each donor compares its four cuts in its own frame. Its assigned pair of
labels then participates in the enclosing ligand's stereo profile. -/
namespace TetraStereo.Engine.RingRecursiveDonors
open OneCenter RawMolecule RingDonorCentroid RingTwoSidedDonors RingAuxiliaryClosureChoice
open RingAlkeneDonors RingRetainedStereoDecision
open private RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children RingAlkeneAuxiliary.coreTree?
  RingAlkeneAuxiliary.cut from TetraStereo.Engine.RingAlkeneAuxiliary
open private strictFrame? from TetraStereo.Engine.RingAuxiliaryClosureChoice
open private Site.labels? packProfile from TetraStereo.Engine.RingAlkeneDonors
open private needsProfile from TetraStereo.Engine.RingTwoSidedDonors
open private small_below child_lt oriented_children from TetraStereo.Engine.RingDonorCentroid
open private no_return_slot from TetraStereo.Engine.RingDonorDemand
open RingCoreDirection (nodes)

private abbrev src := RingAlkeneAuxiliary.source
private abbrev kids := RingAlkeneAuxiliary.children

/-- Start a directed walk into any incidence, including the side pointing
toward the original construction root. Occurrence records are preserved. -/
def enterSide (c : Cursor) (s : CanonicalSourceTree) : Cursor :=
  (⟨c.oriented,none⟩ : Cursor).enter s

/-- After entering a demanded side, the incoming slot of every deeper
constitutional rank table is undemanded. Both cursors can be away from
the construction root. The two metrics are independent. -/
theorem incoming_unrequested {m root path outer view c ks rs i s dst}
    (keys : keysAt? m root path outer view c = some ks) (rank : ranks? ks = some rs)
    (need : needsProfile rs i = true) (slot : c.sides[i]? = some s)
    (walk : Reach (enterSide c s) dst) {address inner ls rr}
    (localKeys : keysAt? m root address inner view dst = some ls) (localRank : ranks? ls = some rr) :
    needsProfile rr 0 = false := by
  obtain ⟨_,a,b,found,other,diff,mass⟩ := RingDonorDemand.requested_partner keys rank need
  obtain rfl := Option.some.inj (slot.symm.trans found)
  have member : b ∈ (kids c.oriented).erase s := by
    rw [show kids c.oriented = c.sides from oriented_children c]
    exact (List.mem_erase_of_ne (show b ≠ s by rintro rfl; exact diff rfl)).mpr (List.mem_of_getElem? other)
  let back := RingAlkeneAuxiliary.cut c.oriented s none
  have hb : b ∈ kids back := by
    simpa [back,kids,RingAlkeneAuxiliary.cut,RingAlkeneAuxiliary.children] using member
  have small : nodes s ≤ nodes back := mass ▸ (child_lt (⟨back,none⟩ : Cursor) hb).le
  obtain ⟨_,atBack,bound⟩ := small_below walk rfl small
  exact no_return_slot localKeys localRank atBack bound

private abbrev Label := Option RingNestedActivePair.Labels

/-- Labels belong to occurrences. Identical atom indices reached by two
different ring walks can carry different labels. -/
private inductive Marked where
  | node (record : CanonicalBranchNode) (label : Label) (children : List Marked)

private structure Ranked where
  head : CanonicalRule3Key
  full : CanonicalRule3Key
  profile : Nat → Nat → ArmProfile

/-- Reconstruct the shallow and deep sibling ordering in the current
focus's metric while retaining the labels computed at the donor foci. -/
private def profileIn? (m : RawMolecule) (dist : Nat → CanonicalBranchNode → Option Nat) :
    Nat → Nat → Marked → Option Ranked
  | 0,_,_ => none
  | fuel+1,depth,.node n label children => do
    let cs ← children.mapM (profileIn? m dist fuel (depth+1))
    let k ← m.canonicalRootKeyAuthoritativeWithRule1b? (dist depth) n true
    let rank (key : Ranked → CanonicalRule3Key) (x : Ranked) :=
      cs.countP fun y => compareCanonicalRule3Keys (key y) (key x) == .lt
    let profiles := cs.map fun x => x.profile (rank Ranked.head x) (rank Ranked.full x)
    return ⟨assembleCanonicalRule3Key k none [],
      assembleCanonicalRule3Key k none (sortCanonicalRule3Keys (cs.map Ranked.full)),
      fun sh de => packProfile sh de profiles label⟩

private def labelAt? (m : RawMolecule) (root : Nat) (path : List Nat) (metric : Metric)
    (view : CanonicalSourceTree) (c : Cursor) (read : Hands)
    (arm? : Nat → CanonicalSourceTree → Option Marked) : Option Label := do
  let rays ← ranks? (← keysAt? m root path metric view c)
  let dist := distance? metric view (src c.tree).history
  let profiles ← c.sides.zipIdx.mapM fun (s,i) => do
    if !needsProfile rays i then return packProfile 0 0 [] none
    let marked ← arm? i s
    let ranked ← profileIn? m dist (2*m.atomCount+3) 1 marked
    return ranked.profile 0 0
  Site.labels? read profiles (.dependent rays)

/-- Compute descendant labels before evaluating the parent. The missing
entry represents the incoming side, whose demand is excluded by
`incoming_unrequested` after the first requested cut. -/
private def mark? (m : RawMolecule) (root : Nat) (metric : Metric) (availability : RootHand)
    (view : CanonicalSourceTree) (read : Hands) : Nat → Cursor → Option Marked
  | 0,_ => none
  | fuel+1,c => do
    let marked ← (kids c.tree).mapM fun u => mark? m root metric availability view read fuel (c.enter u)
    let n := src c.tree
    let label ← match strictFrame? m view root availability n with
      | some site => Site.labels? read [] site
      | none =>
        let arms := (c.back.toList.map fun _ => none) ++ marked.map some
        labelAt? m root n.history.reverse.tail metric view c read (fun i _ => arms[i]?.join)
    return .node n label marked

/-- Recursively assign the demanded ligands, using their actual incidence
cuts even when the query starts at an auxiliary reached from another root. -/
def fromHands? (m : RawMolecule) (read : Hands) (root : Nat) (path : List Nat)
    (metric : Metric) (availability : RootHand) : Option (Option RingNestedActivePair.Labels) := do
  guard (RingAlkeneConfiguration.supported m && m.bonds.all (·.kind == ParsedBondKind.single))
  let view ← RingAlkeneAuxiliary.coreTree? m root []
  let c ← follow? path ⟨view,none⟩
  labelAt? m root path metric view c read fun _ s =>
    mark? m root metric availability view read (2*m.atomCount+3) (enterSide c s)

def fromRaw? (m : RawMolecule) (g : SpatialConfiguration) (root : Nat) (path : List Nat)
    (metric : Metric) (availability : RootHand) :=
  fromHands? m (LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?))
    root path metric availability

open private bind_extends mapM_extends labels_extend from TetraStereo.Engine.RingAlkeneDonors

private theorem labelAt_extends (m : RawMolecule) (root : Nat) (path : List Nat) (metric : Metric)
    (view : CanonicalSourceTree) (c : Cursor) {f g : Hands} (more : ∀ a b, f a = some b → g a = some b)
    {left right : Nat → CanonicalSourceTree → Option Marked}
    (arms : ∀ i s a, left i s = some a → right i s = some a) (out : Label) :
    labelAt? m root path metric view c f left = some out →
      labelAt? m root path metric view c g right = some out := by
  unfold labelAt?
  apply bind_extends (fun _ h => h)
  intro ks
  apply bind_extends (fun _ h => h)
  intro rays
  apply bind_extends (mapM_extends c.sides.zipIdx ?_)
  · intro profiles
    exact labels_extend more profiles _
  · intro (s,i)
    by_cases need : needsProfile rays i
    · simp only [need,Bool.not_true,Bool.false_eq_true,if_false]
      apply bind_extends (fun _ h => h)
      intro _
      apply bind_extends (arms i s)
      exact fun _ _ h => h
    · simp [need]

private theorem mark_extends (m : RawMolecule) (root : Nat) (metric : Metric) (availability : RootHand)
    (view : CanonicalSourceTree) {f g : Hands} (more : ∀ a b, f a = some b → g a = some b)
    (fuel : Nat) (c : Cursor) (out : Marked) :
    mark? m root metric availability view f fuel c = some out →
      mark? m root metric availability view g fuel c = some out := by
  induction fuel generalizing c out with
  | zero => exact id
  | succ d ih =>
    simp only [mark?]
    apply bind_extends (mapM_extends _ fun u => ih (c.enter u))
    intro cs
    cases key : strictFrame? m view root availability (src c.tree) with
    | some site => exact bind_extends (labels_extend more [] site) (fun _ _ h => h)
    | none => exact bind_extends (labelAt_extends m root _ metric view c more (fun _ _ _ h => h)) (fun _ _ h => h)

/-- Any successful reading from a partial table of ordered four-carrier
hands persists for every geometry that realizes those hands. This includes
an exact symmetry tie and both members of a reflected label pair. -/
theorem fromHands_extends (m : RawMolecule) (root : Nat) (path : List Nat) (metric : Metric)
    (availability : RootHand) {f g : Hands} (more : ∀ a b, f a = some b → g a = some b)
    (out : Option RingNestedActivePair.Labels) :
    fromHands? m f root path metric availability = some out →
      fromHands? m g root path metric availability = some out := by
  unfold fromHands?
  apply bind_extends (fun _ h => h)
  intro _
  apply bind_extends (fun _ h => h)
  intro view
  apply bind_extends (fun _ h => h)
  intro c
  exact labelAt_extends m root path metric view c more
    (fun _ s => mark_extends m root metric availability view more _ (enterSide c s))

end TetraStereo.Engine.RingRecursiveDonors
assert_kernel_only TetraStereo.Engine.RingRecursiveDonors.incoming_unrequested
assert_kernel_only TetraStereo.Engine.RingRecursiveDonors.fromHands_extends
