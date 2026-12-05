import TetraStereo.Engine.RingClosureTransport
import TetraStereo.Engine.RingDonorTraversal
import TetraStereo.Engine.RingFrameTransport

/-! Compare closure-origin conventions at a tetrahedral auxiliary on one
fixed saturated digraph. All four incidence cuts retain their original
occurrence records. Deeper stereo donors require strict Rule 1a frames. -/
namespace TetraStereo.Engine.RingAuxiliaryClosureChoice
open OneCenter RawMolecule RingAlkeneAuxiliary RingTwoSidedDonors
open private coreTree? source children component? strictDonorOrder? from TetraStereo.Engine.RingAlkeneAuxiliary
open private needsProfile from TetraStereo.Engine.RingTwoSidedDonors

inductive Metric where
  | construction | auxiliary
  deriving DecidableEq, Repr

inductive RootHand where
  | withheld | measured
  deriving DecidableEq, Repr

/-- Locate the specific real occurrence represented by a closure in the
original tree before measuring from either focus. -/
def origin? (view : CanonicalSourceTree) (n : CanonicalBranchNode) (d : Nat) := do
  guard (d < n.history.tail.length)
  let address := CanonicalComparisonFrame.duplicateRootwardCoordinate n d
  let c ← follow? address.tail ⟨view,none⟩
  let o := source c.tree
  guard (o.atom == n.atom && o.provenance == CanonicalNodeProvenance.realAtom && o.history.reverse == address)
  return o

theorem origin_valid {view n d o} (ok : origin? view n d = some o) :
    o.atom = n.atom ∧ o.provenance = .realAtom ∧
    o.history.reverse = CanonicalComparisonFrame.duplicateRootwardCoordinate n d := by
  unfold origin? at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,test,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  simpa [guard,and_assoc] using test

/-- Address of the represented atom in a multiple-bond copy's extended path.
A fresh endpoint occupies the last position, shared with its real sibling. -/
def bondAddress? (n : CanonicalBranchNode) : Option (List Nat) := do
  let i ← Rule1bRepresentedAtomObservation.canonicalRepresentedSphere? n
  return n.history.reverse.take (i+1)

/-- Read the real occurrence at the indicated address. The stored attachment
depth on a multiple-bond copy is independent of this lookup. -/
def bondOrigin? (view : CanonicalSourceTree) (n : CanonicalBranchNode) := do
  let address ← bondAddress? n
  let c ← follow? address.tail ⟨view,none⟩
  let o := source c.tree
  guard (o.atom == n.atom && o.provenance == CanonicalNodeProvenance.realAtom && o.history.reverse == address)
  return o

theorem bond_origin_valid {v n o} (ok : bondOrigin? v n = some o) :
    o.atom = n.atom ∧ o.provenance = .realAtom ∧ bondAddress? n = some o.history.reverse := by
  obtain ⟨address,path,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,test,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  simp [guard] at test
  exact ⟨test.1,test.2.1,test.2.2 ▸ path⟩

def distance? (metric : Metric) (view : CanonicalSourceTree) (focus : List Nat)
    (depth : Nat) (n : CanonicalBranchNode) : Option Nat := do
  match n.provenance with
  | .realAtom => return depth
  | .ringDuplicate d =>
    let origin ← origin? view n d
    return match metric with
      | .construction => origin.depth
      | .auxiliary => CanonicalComparisonFrame.frameDistance focus origin.history
  | .multipleBondDuplicate _ =>
    let origin ← bondOrigin? view n
    return match metric with
      | .construction => origin.depth
      | .auxiliary => CanonicalComparisonFrame.frameDistance focus origin.history
  | .phantom _ => none

theorem distance_pair {v n d o} (tag : n.provenance = .ringDuplicate d)
    (found : origin? v n d = some o) (focus : List Nat) (depth : Nat) :
    distance? .construction v focus depth n = some o.depth ∧
    distance? .auxiliary v focus depth n = some (CanonicalComparisonFrame.frameDistance focus o.history) := by
  simp [distance?,tag,found]

private def duplicateSlots (k : CanonicalBranchKey) := k.sourceNodes.map fun row =>
  row.map fun (address,n) => (address,n.forcedLeaf)

/-- On a Rule 1a tie, corresponding slots must have the same real/copy
status. Thus distinct real-versus-copy status cannot decide this comparison.
Every admitted real occupies its comparison sphere under both metrics. -/
private def compare? (a b : CanonicalBranchKey) : Option Ordering := do
  let one := compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a
  if one != .eq then return one
  guard (duplicateSlots a == duplicateSlots b)
  return compareCanonicalBranchKeys a b

theorem compared_key {a b o} (found : compare? a b = some o) :
    compareCanonicalBranchKeys a b = o := by
  cases h : compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a with
  | eq =>
    by_cases slots : duplicateSlots a = duplicateSlots b <;>
      simp [compare?,h,slots,guard] at found
    exact found
  | lt => simpa [compare?,compareCanonicalBranchKeys,compareLex,Ordering.byKey,h] using found
  | gt => simpa [compare?,compareCanonicalBranchKeys,compareLex,Ordering.byKey,h] using found

private def strictFrame? (m : RawMolecule) (view : CanonicalSourceTree) (root : Nat)
    (availability : RootHand) (n : CanonicalBranchNode) : Option RingAlkeneDonors.Site := do
  if n.forcedLeaf || (availability == .withheld && n == source view) ||
      decide (RingSharedArmRefusal.Inactive m n.atom) then return .absent
  let rays ← donorRays? m root n.history.reverse.tail view
  guard (rays.all fun a => rays.all fun b => a.atom == b.atom ||
    compareSparseCanonicalLayers compareCIPAtomicLabel a.key.rule1a b.key.rule1a != .eq)
  return .fixed (← strictDonorOrder? m rays)

private structure Branch where
  head : CanonicalRule3Key
  full : CanonicalRule3Key
  tree : RingAlkeneDonors.Tree

/-- Child ranks in the full stereo profile use the same distance convention
as the outer ligand comparison. A deeper requested hand must already be
readable under Rule 1a on its own four original incidence cuts. -/
private def branch? (m : RawMolecule) (view : CanonicalSourceTree) (root : Nat) (availability : RootHand)
    (dist : Nat → CanonicalBranchNode → Option Nat) : Nat → Nat → CanonicalSourceTree → Option Branch
  | 0,_,_ => none
  | fuel+1,depth,t => do
    let cs ← (children t).mapM (branch? m view root availability dist fuel (depth+1))
    let k ← m.canonicalRootKeyAuthoritativeWithRule1b? (dist depth) (source t) true
    let site ← strictFrame? m view root availability (source t)
    let rank (key : Branch → CanonicalRule3Key) (c : Branch) :=
      cs.countP fun b => compareCanonicalRule3Keys (key b) (key c) == .lt
    let kids := cs.map fun c => (rank Branch.head c,rank Branch.full c,c.tree)
    return ⟨assembleCanonicalRule3Key k none [],
      assembleCanonicalRule3Key k none (sortCanonicalRule3Keys (cs.map Branch.full)),.node site (.ofList kids)⟩

abbrev LigandKey := Nat × CanonicalBranchKey

def ranks? (keys : List LigandKey) : Option (List RingAlkeneDonors.Ray) :=
  keys.zipIdx.mapM fun ((atom,k),i) => do
    let row ← keys.mapM fun (_,other) => compare? k other
    return (⟨atom,row.count .gt,some i⟩ : RingAlkeneDonors.Ray)

/-- The four actual cuts and their complete constitutional priorities. -/
def keysAt? (m : RawMolecule) (root : Nat) (path : List Nat) (metric : Metric)
    (view : CanonicalSourceTree) (c : RingDonorCentroid.Cursor) : Option (List LigandKey) := do
  let focus := source c.tree
  let ns := m.writtenNeighbors focus.atom
  guard (m.atomZAt focus.atom == 6 && ns.length == 4 && decide (RingSilentPair.Neighbors m focus.atom ns))
  let sides := c.sides
  guard (sides.all (donorHead m root path) && decide ((sides.map fun s => (source s).atom).Perm ns))
  let dist := distance? metric view focus.history
  let fuel := 2*m.atomCount+3
  sides.mapM fun s => do
    let k ← component? m dist (fun _ _ _ => some none) fuel 1 view s none
    return ((source s).atom,k.constitutional)

def planAt? (m : RawMolecule) (root : Nat) (path : List Nat) (metric : Metric) (availability : RootHand)
    (view : CanonicalSourceTree) (c : RingDonorCentroid.Cursor) : Option Plan := do
  let rays ← ranks? (← keysAt? m root path metric view c)
  let sides := c.sides
  let fuel := 2*m.atomCount+3
  let dist := distance? metric view (source c.tree).history
  let arms ← sides.zipIdx.mapM fun (s,i) => do
    if !needsProfile rays i then return none
    return some (← branch? m view root availability dist fuel 1 s).tree
  return ⟨.dependent rays,arms,fuel⟩

def plan? (m : RawMolecule) (root : Nat) (path : List Nat) (metric : Metric) (availability : RootHand) :
    Option Plan := do
  guard (RingAlkeneConfiguration.supported m && m.bonds.all (·.kind == ParsedBondKind.single))
  let view ← coreTree? m root []
  let c ← follow? path ⟨view,none⟩
  planAt? m root path metric availability view c

def fromRaw? (m : RawMolecule) (g : SpatialConfiguration) (root : Nat) (path : List Nat)
    (metric : Metric) (availability : RootHand) := do
  let p ← plan? m root path metric availability
  p.labels? (LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?))

open RingAlkeneDonors RingRetainedStereoDecision
open private RingDonorTraversal.cmp rank rayOrder_decompose from TetraStereo.Engine.RingDonorTraversal
open private rayOrder? Site.labels? from TetraStereo.Engine.RingAlkeneDonors

/-- Only indices belonging to distinct physical rays of equal earlier
priority can affect the production tetrahedral label or its reflection.
Other slots may even be missing from the profile list. -/
theorem labels_on_tied_slots (rs : List Ray) (xs ys : List ArmProfile)
    (same : ∀ i, needsProfile rs i = true → xs[i]? = ys[i]?) (read : Hands) :
    Site.labels? read xs (.dependent rs) = Site.labels? read ys (.dependent rs) := by
  have uses (a b : Ray) (ha : a ∈ rs) (hb : b ∈ rs)
      (atoms : a.atom ≠ b.atom) (tie : a.priority = b.priority) {i} (atSlot : a.child = some i) :
      needsProfile rs i = true := by
    apply List.any_eq_true.mpr
    refine ⟨a,ha,?_⟩
    simp only [atSlot,beq_self_eq_true,Bool.true_and]
    exact List.any_eq_true.mpr ⟨b,hb,by simp [atoms,tie]⟩
  have order (rev : Bool) : rayOrder? xs rev rs = rayOrder? ys rev rs := by
    rw [rayOrder_decompose,rayOrder_decompose]
    congr 1
    apply RingFrameTransport.mapM_congr_mem
    intro a ha
    unfold rank
    congr 1
    apply RingFrameTransport.mapM_congr_mem
    intro b hb
    by_cases tie : a.priority = b.priority
    · by_cases atoms : a.atom = b.atom
      · simp [RingDonorTraversal.cmp,tie,atoms]
      · cases p : a.child with
        | none => simp [RingDonorTraversal.cmp,tie,atoms,p]
        | some i =>
          have x := same i (uses a b ha hb atoms tie p)
          cases q : b.child with
          | none => simp [RingDonorTraversal.cmp,tie,atoms,p,q]
          | some j =>
            have y := same j (uses b a hb ha (Ne.symm atoms) tie.symm q)
            simp [RingDonorTraversal.cmp,tie,atoms,p,q,x,y]
    · simp [RingDonorTraversal.cmp,tie]
  simp only [Site.labels?,order]

end TetraStereo.Engine.RingAuxiliaryClosureChoice
assert_kernel_only TetraStereo.Engine.RingAuxiliaryClosureChoice.distance_pair
assert_kernel_only TetraStereo.Engine.RingAuxiliaryClosureChoice.labels_on_tied_slots
assert_kernel_only TetraStereo.Engine.RingAuxiliaryClosureChoice.origin_valid
assert_kernel_only TetraStereo.Engine.RingAuxiliaryClosureChoice.compared_key
