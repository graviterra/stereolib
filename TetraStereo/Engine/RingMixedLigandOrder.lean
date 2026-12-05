import TetraStereo.Engine.RingMixedPrecedence

/-! Certify mixed-slot precedence throughout the child sorts of an actual
retained component. An unresolved sibling comparison can refuse the build. -/
namespace TetraStereo.Engine.RingMixedLigandOrder
open OneCenter RawMolecule RingMixedPrecedence RingAuxiliaryClosureChoice
open private listMap from TetraStereo.Engine.RingMixedPrecedence
open private source children cut component? coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
abbrev Cmp (α : Type) := α → α → Option Ordering

private def Extends (a b : Option α) := ∀ v, a = some v → b = some v
private theorem bind_ext {a b : Option α} {f g : α → Option β} (pre : Extends a b)
    (next : ∀ x, Extends (f x) (g x)) : Extends (a.bind f) (b.bind g) := by
  intro v h
  obtain ⟨x,hx,hv⟩ := Option.bind_eq_some_iff.mp h
  simp [pre x hx,next x v hv]

private theorem each {f g : α → Option β} (h : ∀ a, Extends (f a) (g a)) (xs : List α) :
    Extends (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact fun _ => id
  | cons a as ih =>
    simp only [List.mapM_cons,bind_pure_comp]
    apply bind_ext (h a)
    intro v w hit
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hit
    simp [ih _ ht]

def byPolicy? (p : Policy) (a b : CanonicalBranchKey) : Option Ordering := do
  let atomic := compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a
  if atomic != .eq then return atomic
  guard (a.complete && b.complete)
  return ordering p a b (← attach? a) (← attach? b)

private theorem policy_ext (p : Policy) (a b : CanonicalBranchKey) :
    Extends (RingMixedPrecedence.compare? a b) (byPolicy? p a b) := by
  unfold RingMixedPrecedence.compare? byPolicy?
  dsimp only
  split
  · exact fun _ => id
  · apply bind_ext (fun _ => id)
    intro _
    apply bind_ext (fun _ => id)
    intro x
    apply bind_ext (fun _ => id)
    intro y
    apply bind_ext (fun _ => id)
    intro z o ok
    exact congrArg some ((consensus_iff _ _ _ _ _).mp ok p)

private def cmp3 (cmp : Cmp CanonicalBranchKey) (a b : CanonicalRule3Key) :=
  (cmp a.constitutional b.constitutional).map fun o =>
    o.then (compareSparseCanonicalLayers compare a.rule3 b.rule3)

private theorem projected (a b : CanonicalBranchKey) :
    compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a =
    compareSparseCanonicalLayers compareRule1aValue (mapCanonicalAtomicLayers a.rule1a)
      (mapCanonicalAtomicLayers b.rule1a) := by
  apply listMap
  intro u v
  apply listMap
  rintro ⟨l,x⟩ ⟨r,y⟩
  simp only [compareSparseCanonicalEntry,compareLex,Ordering.byKey,canonicalAtomicEntryValue,
    compareCIPAtomicLabel_eq_compare_labelValue]

private theorem sibling_native (a b : CanonicalRule3Key) :
    Extends (cmp3 RingMixedPrecedence.compare? a b) (some (compareCanonicalRule3Keys a b)) := by
  intro o hit
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hit
  have eqn := compareCanonicalBranchKeys_eq_of_eq_some _ _ _ (compatible hv)
  rw [← eqn]
  simp only [compareCanonicalRule3Keys,canonicalRule3Observable,compareCanonicalRule3Observable,
    compareConstitutionalObservable,compareCanonicalBranchKeys,compareLex,Ordering.byKey,projected]

private theorem sibling_policy (p : Policy) (a b : CanonicalRule3Key) :
    Extends (cmp3 RingMixedPrecedence.compare? a b) (cmp3 (byPolicy? p) a b) := by
  intro o hit
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hit
  simp [cmp3,policy_ext p _ _ v hv]

private def insert (c : Cmp α) (a : α) : List α → Option (List α)
  | [] => some [a]
  | b::bs => do
    if (← c a b) == .lt then return b :: (← insert c a bs)
    else return a :: b :: bs

private def sort (c : Cmp α) : List α → Option (List α)
  | [] => some []
  | a::as => do insert c a (← sort c as)

private theorem insert_ext {c d : Cmp α} (h : ∀ a b, Extends (c a b) (d a b)) (a : α) (bs : List α) :
    Extends (insert c a bs) (insert d a bs) := by
  induction bs with
  | nil => exact fun _ => id
  | cons b bs ih =>
    unfold insert
    apply bind_ext (h a b)
    intro o
    split
    · exact bind_ext ih (fun _ _ => id)
    · exact fun _ => id

private theorem sort_ext {c d : Cmp α} (h : ∀ a b, Extends (c a b) (d a b)) (xs : List α) :
    Extends (sort c xs) (sort d xs) := by
  induction xs with
  | nil => exact fun _ => id
  | cons a as ih => exact bind_ext ih (insert_ext h a)

private def ordinary (a b : CanonicalRule3Key) := some (compareCanonicalRule3Keys a b)

private theorem ordinary_insert (a : CanonicalRule3Key) (bs : List CanonicalRule3Key) :
    insert ordinary a bs = some (insertCanonicalRule3Key a bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases h : compareCanonicalRule3Keys a b <;> simp [insert,ordinary,insertCanonicalRule3Key,-compareCanonicalRule3Keys_eq_compareObservable,h,ih]

private theorem ordinary_sort (xs : List CanonicalRule3Key) :
    sort ordinary xs = some (sortCanonicalRule3Keys xs) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [sort,sortCanonicalRule3Keys,ih,ordinary_insert]

private abbrev Distance := Nat → CanonicalBranchNode → Option Nat
private abbrev Edge := Nat → CanonicalSourceTree → CanonicalSourceTree → Option (Option CanonicalRule3Observation)

/-- Use precisely the production cut, depth, edge observations, stable
insertion order and addressed key assembly, parameterizing child comparisons. -/
def build (cmp : Cmp CanonicalRule3Key) (m : RawMolecule) (dist : Distance) (edge : Edge) :
    Nat → Nat → CanonicalSourceTree → CanonicalSourceTree → Option CanonicalRule3Observation →
      Option CanonicalRule3Key
  | 0,_,_,_,_ => none
  | k+1,depth,back,t,obs => do
    let keys ← (children t).mapM fun child => do
      let near := cut t child (some back)
      let val ← edge (source back).atom near child
      build cmp m dist edge k (depth+1) near child val
    let root ← m.canonicalRootKeyAuthoritativeWithRule1b? (dist depth) (source t) true
    return assembleCanonicalRule3Key root obs (← sort cmp keys)

private theorem build_ext {c d : Cmp CanonicalRule3Key} (h : ∀ a b, Extends (c a b) (d a b))
    (m dist edge fuel depth back t obs) :
    Extends (build c m dist edge fuel depth back t obs) (build d m dist edge fuel depth back t obs) := by
  induction fuel generalizing depth back t obs with
  | zero => exact fun _ => id
  | succ k ih =>
    unfold build
    apply bind_ext
    · apply each
      intro u
      exact bind_ext (fun _ => id) (fun v => ih _ _ _ v)
    · intro keys
      apply bind_ext (fun _ => id)
      intro root
      exact bind_ext (sort_ext h keys) (fun _ _ => id)

private theorem ordinary_build (m dist edge fuel depth back t obs) :
    build ordinary m dist edge fuel depth back t obs = component? m dist edge fuel depth back t obs := by
  induction fuel generalizing depth back t obs with
  | zero => rfl
  | succ k ih => simp only [build,component?,ih,ordinary_sort]; rfl

private def side? (cs : List CanonicalSourceTree) (id : Nat) : Option CanonicalSourceTree := do
  let [t] := cs.filter (fun u => (source u).atom == id) | none
  return t

/-- Compare incident ligands at a real focus on a fixed retained tree.
The raw graph must build successfully and each requested incident atom must
identify a unique side. The metric supplies the distance for same-kind slots. -/
private def query (sibling : Cmp CanonicalRule3Key) (finish : Cmp CanonicalBranchKey)
    (m : RawMolecule) (root : Nat) (path : List Nat) (metric : Metric) (left right : Nat) := do
  let view ← coreTree? m root []
  let c ← RingTwoSidedDonors.follow? path ⟨view,none⟩
  guard ((source c.tree).provenance == CanonicalNodeProvenance.realAtom)
  let arm := fun id => do
    let t ← side? c.sides id
    build sibling m (distance? metric view (source c.tree).history) (fun _ _ _ => some none)
      (2*m.atomCount+3) 1 view t none
  let x ← arm left
  let y ← arm right
  finish x.constitutional y.constitutional

def certified := query (cmp3 RingMixedPrecedence.compare?) RingMixedPrecedence.compare?
def under (p : Policy) := query (cmp3 (byPolicy? p)) (byPolicy? p)

private theorem query_ext {c d : Cmp CanonicalRule3Key} {x y : Cmp CanonicalBranchKey}
    (h : ∀ a b, Extends (c a b) (d a b)) (k : ∀ a b, Extends (x a b) (y a b))
    (m root path metric left right) :
    Extends (query c x m root path metric left right) (query d y m root path metric left right) := by
  unfold query
  apply bind_ext (fun _ => id)
  intro v
  apply bind_ext (fun _ => id)
  intro cursor
  apply bind_ext (fun _ => id)
  intro _
  apply bind_ext (bind_ext (fun _ => id) (fun _ => build_ext h _ _ _ _ _ _ _ _))
  intro a
  apply bind_ext (bind_ext (fun _ => id) (fun _ => build_ext h _ _ _ _ _ _ _ _))
  intro b
  exact k _ _

/-- One successful run certifies the same result when every sibling sort and
the final comparison are recomputed with any one mixed precedence policy. -/
theorem all_policies {m root path metric left right o}
    (ok : certified m root path metric left right = some o) (p : Policy) :
    under p m root path metric left right = some o :=
  query_ext (sibling_policy p) (policy_ext p) _ _ _ _ _ _ _ ok

/-- The original component compiler and safe native constitutional comparator
reproduce every certified comparison. -/
def native (m : RawMolecule) (root : Nat) (path : List Nat) (metric : Metric) (left right : Nat) := do
  let view ← coreTree? m root []
  let c ← RingTwoSidedDonors.follow? path ⟨view,none⟩
  guard ((source c.tree).provenance == CanonicalNodeProvenance.realAtom)
  let arm := fun id => do
    let t ← side? c.sides id
    component? m (distance? metric view (source c.tree).history) (fun _ _ _ => some none)
      (2*m.atomCount+3) 1 view t none
  let x ← arm left
  let y ← arm right
  compareCanonicalBranchKeys? x.constitutional y.constitutional

theorem native_exact {m root path metric left right o}
    (ok : certified m root path metric left right = some o) :
    native m root path metric left right = some o := by
  have hit := query_ext sibling_native (fun _ _ _ => compatible) _ _ _ _ _ _ _ ok
  change query ordinary compareCanonicalBranchKeys? m root path metric left right = some o at hit
  simpa only [native,query,ordinary_build] using hit

/-- Rank the four distinct neighbours and verify all six strict comparisons.
An equal pair requires later stereochemical rules outside this reader. -/
private def rank? (m : RawMolecule) (root : Nat) (path : List Nat) (cmp : Cmp Nat) :
    Option (List Nat) := do
  let site := path.getLast?.getD root
  let ns := m.writtenNeighbors site
  guard (m.atomZAt site == 6 && ns.length == 4 && decide ns.Nodup)
  let ranked ← sort cmp ns
  guard (decide (ranked.Pairwise fun a b => cmp a b = some .gt))
  return ranked

private theorem rank_ext {m root path} {c d : Cmp Nat} (h : ∀ a b, Extends (c a b) (d a b)) :
    Extends (rank? m root path c) (rank? m root path d) := by
  unfold rank?
  apply bind_ext (fun _ => id)
  intro _
  apply bind_ext (sort_ext h _)
  intro ranked v hit
  by_cases ok : ranked.Pairwise fun a b => c a b = some .gt
  · have target := ok.imp (fun {a b} cmp => h a b .gt cmp)
    simpa [guard,ok,target] using hit
  · simp [guard,ok] at hit

def ranks? (m : RawMolecule) (root : Nat) (path : List Nat) (metric : Metric) :=
  rank? m root path (certified m root path metric)

def policyRanks? (p : Policy) (m : RawMolecule) (root : Nat) (path : List Nat) (metric : Metric) :=
  rank? m root path (under p m root path metric)

theorem ranks_all {m root path metric order} (ok : ranks? m root path metric = some order) (p : Policy) :
    policyRanks? p m root path metric = some order :=
  rank_ext (fun _ _ _ hit => all_policies hit p) _ ok

/-- Local tetrahedral readback from the supplied coordinates, with the same
ranks for every mixed-slot convention at this fixed duplicate metric. -/
def hand? (m : RawMolecule) (g : SpatialConfiguration) (root : Nat) (path : List Nat) (metric : Metric) :=
  (ranks? m root path metric).bind (LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?))

theorem hand_all {m g root path metric h} (ok : hand? m g root path metric = some h) (p : Policy) :
    ((policyRanks? p m root path metric).bind
      (LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?))) = some h := by
  obtain ⟨order,ranks,hand⟩ := Option.bind_eq_some_iff.mp ok
  simp [ranks_all ranks p,hand]

end TetraStereo.Engine.RingMixedLigandOrder
assert_kernel_only TetraStereo.Engine.RingMixedLigandOrder.all_policies
assert_kernel_only TetraStereo.Engine.RingMixedLigandOrder.native_exact
assert_kernel_only TetraStereo.Engine.RingMixedLigandOrder.ranks_all
assert_kernel_only TetraStereo.Engine.RingMixedLigandOrder.hand_all
