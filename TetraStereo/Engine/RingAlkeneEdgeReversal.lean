import TetraStereo.Engine.RingDonorCentroid

/-! Evaluate a remote Rule 3 bond from either of its two existing cut
components, including inside nested reference comparisons. -/
set_option autoImplicit false
namespace TetraStereo.Engine.RingAlkeneEdgeReversal
open OneCenter RingAlkeneAuxiliary
open RawMolecule (CanonicalSourceTree CanonicalRule3Observation)
open LocalizedGenericMarkedRecalculation (Geometry)
open private RingAlkeneAuxiliary.source RingAlkeneAuxiliary.EdgeReader
  RingAlkeneAuxiliary.reference? RingAlkeneAuxiliary.observer
  RingAlkeneAuxiliary.planWithCore? RingAlkeneAuxiliary.planEnd?
  RingAlkeneAuxiliary.donorRoot RingAlkeneAuxiliary.exterior? RingAlkeneAuxiliary.side?
  RingAlkeneAuxiliary.forwardTree RingAlkeneAuxiliary.orderSides
  RingAlkeneAuxiliary.Frame.row RingAlkeneAuxiliary.Frame.col RingAlkeneAuxiliary.Frame.rev
  RingAlkeneAuxiliary.comparisonRoot? RingAlkeneAuxiliary.children RingAlkeneAuxiliary.cut
  RingAlkeneAuxiliary.unresolved RingAlkeneAuxiliary.certainRank? RingAlkeneAuxiliary.certainRank_iff
  RingAlkeneAuxiliary.rankWithOccurrences? RingAlkeneAuxiliary.Slot from TetraStereo.Engine.RingAlkeneAuxiliary

private abbrev Tree := CanonicalSourceTree
private abbrev Stack := List (Nat × Nat)
private abbrev Reader := RingAlkeneAuxiliary.EdgeReader
private abbrev atom (t : Tree) := (RingAlkeneAuxiliary.source t).atom
private def bond (t u : Tree) := (min (atom t) (atom u),max (atom t) (atom u))

/-- Reading the same ordered references from the opposite end of the bond. -/
def EndSymmetric (read : RingAlkeneAuxiliary.Frame → Option Bool) :=
  ∀ p q a b x y, read ⟨q,p,x,y,a,b⟩ = read ⟨p,q,a,b,x,y⟩

theorem measure_symmetric (g : Geometry) : EndSymmetric (fun f => f.measure g) :=
  RingMonoalkeneReport.Exocyclic.cis_transpose g

private theorem twins_comm (m : RawMolecule) (p q : Nat) :
    nonstereogenicBond m p q = nonstereogenicBond m q p := by
  have swap (a b c d : Bool) : (a || b || c || d) = (b || a || d || c) := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  exact swap _ _ _ _

private def pairClass (read : RingAlkeneAuxiliary.Frame → Option Bool) (p q : Nat)
    (left right : Option (Nat × Nat)) : Option (Option OfficialRule3Geometry) := do
  let (a,b) ← left
  let (x,y) ← right
  let cis ← read ⟨p,q,a,b,x,y⟩
  return some (if cis then .seqcis else .seqtrans)

private theorem pair_reverse (read : RingAlkeneAuxiliary.Frame → Option Bool) (sym : EndSymmetric read) (p q : Nat)
    (left right : Option (Nat × Nat)) : pairClass read q p right left = pairClass read p q left right := by
  rcases left with _ | ⟨a,b⟩ <;> rcases right with _ | ⟨x,y⟩ <;> try rfl
  change (read ⟨q,p,x,y,a,b⟩ >>= _) = (read ⟨p,q,a,b,x,y⟩ >>= _)
  rw [sym p q a b x y]

/-- The outer option records a failed calculation. The inner option records
whether this edge carries a Rule 3 observation. -/
private def geometry? (m : RawMolecule) (read : RingAlkeneAuxiliary.Frame → Option Bool) (center : Nat)
    (next : Option Reader) (active : Stack) (near far : Tree) : Option (Option OfficialRule3Geometry) := do
  let p := atom near
  let q := atom far
  if (RingAlkeneAuxiliary.source near).forcedLeaf || (RingAlkeneAuxiliary.source far).forcedLeaf ||
      m.bondOrder p q != 2 then return none
  guard (p != center && q != center)
  if nonstereogenicBond m p q then return some .nonstereogenic
  guard (!active.contains (bond near far))
  let recurse ← next
  pairClass read p q (RingAlkeneAuxiliary.reference? m recurse near far)
    (RingAlkeneAuxiliary.reference? m recurse far near)

private theorem geometry_reverse (m : RawMolecule) (read : RingAlkeneAuxiliary.Frame → Option Bool) (sym : EndSymmetric read)
    (center : Nat) (next : Option Reader) (active : Stack) (near far : Tree) :
    geometry? m read center next active far near = geometry? m read center next active near far := by
  simp only [geometry?,m.bondOrder_symm (atom far) (atom near),twins_comm m (atom far) (atom near),
    Bool.or_comm (RingAlkeneAuxiliary.source far).forcedLeaf (RingAlkeneAuxiliary.source near).forcedLeaf,
    Bool.and_comm (atom far != center) (atom near != center),bond,
    min_comm (atom far) (atom near),max_comm (atom far) (atom near),
    pair_reverse read sym (atom near) (atom far)]

private def addressed (entry : Nat) (near far : Tree) (g : Option OfficialRule3Geometry) :=
  g.map fun k => (⟨bond near far,atom near,atom far,some entry,k⟩ : CanonicalRule3Observation)

private def continuation (m : RawMolecule) (read : RingAlkeneAuxiliary.Frame → Option Bool) (center : Nat)
    (active : Stack) (near far : Tree) : Nat → Option Reader
  | 0 => none
  | d+1 => some (RingAlkeneAuxiliary.observer m read center d (bond near far::active))

private theorem observer_step (m : RawMolecule) (read : RingAlkeneAuxiliary.Frame → Option Bool) (center fuel entry : Nat)
    (active : Stack) (near far : Tree) :
    RingAlkeneAuxiliary.observer m read center fuel active entry near far =
      (geometry? m read center (continuation m read center active near far fuel) active near far).map
        (addressed entry near far) := by
  rw [RingAlkeneAuxiliary.observer]
  cases fuel <;> simp only [geometry?,continuation,atom,bond,pairClass]
  all_goals split <;> first | rfl | skip
  all_goals
    by_cases twins : nonstereogenicBond m (atom near) (atom far)
    all_goals simp [Option.map_bind,addressed,bond,twins]

/-- Any policy may choose the evaluation direction anew on each cut and
at each recursive dependency. The chemical construction root stays fixed. -/
abbrev Policy := Nat → List (Nat × Nat) → CanonicalSourceTree → CanonicalSourceTree → Bool

def observe (policy : Policy) (m : RawMolecule) (read : RingAlkeneAuxiliary.Frame → Option Bool) (center : Nat) :
    Nat → Stack → Reader
  | fuel,active,entry,near,far =>
    let next := match fuel with
      | 0 => none
      | d+1 => some (observe policy m read center d (bond near far::active))
    let value := if policy fuel active near far then geometry? m read center next active far near
      else geometry? m read center next active near far
    value.map (addressed entry near far)

theorem observe_eq (policy : Policy) (m : RawMolecule) (read : RingAlkeneAuxiliary.Frame → Option Bool) (sym : EndSymmetric read)
    (center fuel : Nat) (active : Stack) :
    observe policy m read center fuel active = RingAlkeneAuxiliary.observer m read center fuel active := by
  induction fuel generalizing active with
  | zero =>
    funext entry near far
    rw [observer_step]
    simp [observe,continuation,geometry_reverse m read sym center none active near far]
  | succ d ih =>
    funext entry near far
    rw [observer_step]
    simp [observe,continuation,ih,geometry_reverse m read sym center _ active near far]

/-- Retain the identity and geometry of the bond while writing the evidence
at its reversed incidence. The predecessor is supplied by the new walk. -/
def reverseAddress (entry : Nat) (o : CanonicalRule3Observation) : CanonicalRule3Observation :=
  {o with near := o.far, far := o.near, entry? := some entry}

theorem observer_reverse (m : RawMolecule) (read : RingAlkeneAuxiliary.Frame → Option Bool) (sym : EndSymmetric read)
    (center fuel i j : Nat) (active : Stack) (near far : Tree) :
    RingAlkeneAuxiliary.observer m read center fuel active j far near =
      (RingAlkeneAuxiliary.observer m read center fuel active i near far).map
        (Option.map (reverseAddress j)) := by
  rw [observer_step,observer_step]
  have unit : bond far near = bond near far := by simp [bond,min_comm,max_comm]
  have step : continuation m read center active far near fuel = continuation m read center active near far fuel := by
    cases fuel <;> simp [continuation,unit]
  rw [step,geometry_reverse m read sym center _ active near far]
  cases geometry? m read center _ active near far with
  | none => rfl
  | some v => cases v <;> simp [addressed,reverseAddress,unit]



theorem plan_transport (policy : Policy) (m : RawMolecule) (g : Geometry) (p q : Nat) :
    RingAlkeneAuxiliary.planWithCore? m
      (observe policy m (fun f => f.measure g) p (frames m).length [])
      (RingAlkeneAuxiliary.donorRoot m) p q =
    RingAlkeneAuxiliary.planEnd? m (fun f => f.measure g) p q := by
  rw [observe_eq policy m _ (measure_symmetric g)]
  rfl

/-- Read the reference order when the complete atomic-number comparison
at this end of this cut is already strict. -/
private def atomicReference? (m : RawMolecule) (side other : Tree) : Option (Nat × Nat) := do
  let (a,b) ← RingAlkeneAuxiliary.exterior? m (atom side) (atom other)
  let x ← RingAlkeneAuxiliary.side? side a
  let y ← RingAlkeneAuxiliary.side? side b
  let layers := RingAlkeneLocality.atomicLayers m (2*m.atomCount+3)
  RingAlkeneAuxiliary.orderSides a b (RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel
    (layers (RingAlkeneAuxiliary.forwardTree x)) (layers (RingAlkeneAuxiliary.forwardTree y)))

private theorem atomic_reference (m : RawMolecule) (edge : Reader) (s t : Tree) (u : Nat × Nat)
    (ok : atomicReference? m s t = some u) : RingAlkeneAuxiliary.reference? m edge s t = some u := by
  unfold atomicReference? at ok
  obtain ⟨⟨a,b⟩,ex,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨y,hy,result⟩ := Option.bind_eq_some_iff.mp rest
  unfold RingAlkeneAuxiliary.reference?
  simp only [ex,Option.bind_eq_bind,Option.bind_some,hx,hy]
  dsimp only at result
  generalize RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel
    (RingAlkeneLocality.atomicLayers m (2*m.atomCount+3) (RingAlkeneAuxiliary.forwardTree x))
    (RingAlkeneLocality.atomicLayers m (2*m.atomCount+3) (RingAlkeneAuxiliary.forwardTree y)) = o at result ⊢
  cases o <;> first | contradiction | exact result

/-- A strict atomic comparison at each side supplies an occurrence-specific
physical frame without asking for any nested stereo observation. -/
def atomicFrame? (m : RawMolecule) (center : Nat) (s t : Tree) : Option RingAlkeneAuxiliary.Frame := do
  guard (!( (RingAlkeneAuxiliary.source s).forcedLeaf || (RingAlkeneAuxiliary.source t).forcedLeaf ||
    m.bondOrder (atom s) (atom t) != 2) && (atom s != center && atom t != center) &&
    !nonstereogenicBond m (atom s) (atom t))
  let (a,b) ← atomicReference? m s t
  let (x,y) ← atomicReference? m t s
  return ⟨atom s,atom t,a,b,x,y⟩

theorem observer_of_atomicFrame (m : RawMolecule) (read : RingAlkeneAuxiliary.Frame → Option Bool)
    (center d entry : Nat) (active : Stack) (s t : Tree) (f : RingAlkeneAuxiliary.Frame)
    (ok : atomicFrame? m center s t = some f) (free : bond s t ∉ active) :
    RingAlkeneAuxiliary.observer m read center (d+1) active entry s t =
      (read f).map (fun c => some ⟨bond s t,atom s,atom t,some entry,if c then .seqcis else .seqtrans⟩) := by
  unfold atomicFrame? at ok
  obtain ⟨_,valid,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨a,b⟩,left,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨x,y⟩,right,out⟩ := Option.bind_eq_some_iff.mp rest
  cases out
  unfold guard at valid
  split at valid <;> try contradiction
  rename_i checks
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at checks
  obtain ⟨⟨live,away⟩,stereo⟩ := checks
  rw [observer_step]
  simp [geometry?,live,away,stereo,free,continuation,guard,pairClass,addressed,
    atomic_reference m _ _ _ _ left,atomic_reference m _ _ _ _ right]
  cases read ⟨atom s,atom t,a,b,x,y⟩ <;> rfl

/-- The same physical alkene can be seen from either end with independently
exchanged references at the two ends. -/
def reorderFrame (f : RingAlkeneAuxiliary.Frame) (row col rev : Bool) :=
  let x := if row then RingAlkeneAuxiliary.Frame.row f else f
  let y := if col then RingAlkeneAuxiliary.Frame.col x else x
  if rev then RingAlkeneAuxiliary.Frame.rev y else y

private theorem measure_reordered (g : Geometry) (f : RingAlkeneAuxiliary.Frame) (row col rev : Bool) :
    (reorderFrame f row col rev).measure g = (f.measure g).map (fun v => if row != col then !v else v) := by
  obtain ⟨p,q,a,b,x,y⟩ := f
  cases row <;> cases col <;> cases rev <;>
    simp [reorderFrame,RingAlkeneAuxiliary.Frame.row,RingAlkeneAuxiliary.Frame.col,RingAlkeneAuxiliary.Frame.rev,
      RingAlkeneAuxiliary.Frame.measure,RingMonoalkeneReport.Exocyclic.cis_transpose g p q,
      RingMonoalkeneReport.Exocyclic.cis_exchange g p q _ _ x y,RingMonoalkeneReport.Exocyclic.cis_rows g p q a b,
      Function.comp_def]

/-- Across distinct occurrences with certified atomic reference frames, one
four-ray measurement suffices. Exactly one reference exchange reverses a
defined class. Endpoint reversal and two reference exchanges preserve it. -/
theorem transport_atomic_occurrence (m : RawMolecule) (g : Geometry) (f : RingAlkeneAuxiliary.Frame)
    (center d entry : Nat) (active : Stack) (s t : Tree) (row col rev : Bool)
    (ok : atomicFrame? m center s t = some (reorderFrame f row col rev)) (free : bond s t ∉ active) :
    RingAlkeneAuxiliary.observer m (fun h => h.measure g) center (d+1) active entry s t =
      (f.measure g).map (fun v => some ⟨bond s t,atom s,atom t,some entry,
        if (if row != col then !v else v) then .seqcis else .seqtrans⟩) := by
  rw [observer_of_atomicFrame _ _ _ _ _ _ _ _ _ ok free,measure_reordered]
  cases f.measure g <;> rfl

/-- Compare two specified, constitutionally tied ligands at a focus of any
coordination number, using the original root and all unresolved occurrences
on those two arms. -/
private def tiedArms? (m : RawMolecule) (g : Geometry) (p a b : Nat) :
    Option (Tree × List RingAlkeneAuxiliary.Slot) := do
  guard (a != b && (m.writtenNeighbors p).contains a && (m.writtenNeighbors p).contains b)
  let x ← RingMonoalkeneReport.key? m p a
  let y ← RingMonoalkeneReport.key? m p b
  guard (RawMolecule.compareCanonicalBranchKeys x y == Ordering.eq)
  let root ← RingAlkeneAuxiliary.comparisonRoot? m p
  let edge := RingAlkeneAuxiliary.observer m (fun f => f.measure g) p (frames m).length []
  let slots := fun id => do
    let [arm] := (RingAlkeneAuxiliary.children root).filter
      (fun t => atom t == id && !(RingAlkeneAuxiliary.source t).forcedLeaf) | none
    return RingAlkeneAuxiliary.unresolved m p edge (m.atomCount+2) (RingAlkeneAuxiliary.cut root arm none) arm
  return (root,(← slots a) ++ (← slots b))

/-- First deciding Rule 3 sphere when every completion of missing
occurrences agrees. Both ligands are neighbours of the queried atom. -/
def certainLigandRank? (m : RawMolecule) (g : Geometry) (p a b : Nat) := do
  let (root,slots) ← tiedArms? m g p a b
  RingAlkeneAuxiliary.certainRank? m
    (RingAlkeneAuxiliary.observer m (fun f => f.measure g) p (frames m).length []) root a b slots

theorem certainLigandRank_iff (m : RawMolecule) (g : Geometry) (p a b : Nat) (r : Rank) :
    certainLigandRank? m g p a b = some r ↔ ∃ root slots, tiedArms? m g p a b = some (root,slots) ∧
      ∀ assignment, RingAlkeneAuxiliary.rankWithOccurrences? m
        (RingAlkeneAuxiliary.observer m (fun f => f.measure g) p (frames m).length [])
        root a b slots assignment = some r := by
  simp only [certainLigandRank?,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    RingAlkeneAuxiliary.certainRank_iff]

end TetraStereo.Engine.RingAlkeneEdgeReversal
assert_kernel_only TetraStereo.Engine.RingAlkeneEdgeReversal.observe_eq
assert_kernel_only TetraStereo.Engine.RingAlkeneEdgeReversal.observer_reverse
assert_kernel_only TetraStereo.Engine.RingAlkeneEdgeReversal.plan_transport
assert_kernel_only TetraStereo.Engine.RingAlkeneEdgeReversal.observer_of_atomicFrame
assert_kernel_only TetraStereo.Engine.RingAlkeneEdgeReversal.transport_atomic_occurrence
assert_kernel_only TetraStereo.Engine.RingAlkeneEdgeReversal.certainLigandRank_iff
