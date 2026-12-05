import TetraStereo.Engine.RingRule3Routes

/-! Tetrahedral donor priority after a complete Rule 3 tie on a specified alkene ancestry. -/
namespace TetraStereo.Engine.RingDonorRoutes
open OneCenter RawMolecule RingAlkeneAuxiliary RingRoutePriorityBounds
open RingRule3Routes (routeTrees? constitution?)
open LocalizedGenericMarkedRecalculation (Geometry readback?)
open private exterior? rootedKey? observer observer_independent donorArm? from TetraStereo.Engine.RingAlkeneAuxiliary

abbrev Reading := RingAlkeneAuxiliary.Frame → Option Bool

/-- A later pass requires two successful occurrence compiles and agreement
on every addressed Rule 3 layer, including each individual priority. -/
private def tiedArms? (m : RawMolecule) (read : Reading) (p q : Nat) (past : List Nat) := do
  let (a,b) ← exterior? m p q
  guard ((← constitution? m p a b past) == Ordering.eq)
  let (origin,view) ← routeTrees? m p past
  let x ← rootedKey? m read p a view
  let y ← rootedKey? m read p b view
  guard (x.rule3 == y.rule3)
  return (a,b,origin,view)

/-- A refusal, or two unmatched sparse observations, cannot act as the
lower-rule tie admitting a tetrahedral comparison. -/
theorem tiedArms_evidence {m read p q past a b origin view}
    (ok : tiedArms? m read p q past = some (a,b,origin,view)) :
    constitution? m p a b past = some .eq ∧
    ∃ x y, rootedKey? m read p a view = some x ∧ rootedKey? m read p b view = some y ∧
      x.rule3 = y.rule3 := by
  unfold tiedArms? at ok
  simp only [Option.bind_eq_bind] at ok
  grind [Option.bind_eq_some_iff, guard]

/-- Read the tetrahedral reference rays in the original construction tree.
The ancestry edges connect the origin to the target axis. Only the target
C=C is counted once while traversing this connected core. An exterior return
keeps its copies. This selects an explicit core-copy policy for the donor read. -/
private def donors? (m : RawMolecule) (read : Reading) (p q : Nat) (past : List Nat) := do
  let (a,b,origin,view) ← tiedArms? m read p q past
  let axis := [(p,q)]
  let chain := past ++ [p]
  let core := (chain.zip chain.tail) ++ axis
  let projected := RingCoreCopies.project (RingCoreCopies.joins core) (RingCoreCopies.joins axis) origin
  let edge := observer m read p (frames m).length []
  return (a,b,← donorArm? m view projected edge a,← donorArm? m view projected edge b)

inductive Outcome where
  | early (rank : Rank)
  | donors (a b : Nat) (result : RingRetainedStereoDecision.Result)
  deriving Repr, DecidableEq

def Outcome.senior? : Outcome → Option Nat
  | .early r => some r.senior
  | .donors a b r => if r.score > 0 then some a else if r.score < 0 then some b else none

/-- Zero donor score is a completed comparison through the supported
tetrahedral passes. Failure to read a required frame gives no outcome. -/
def compare? (m : RawMolecule) (read : Reading) (hands : RingAlkeneDonors.Hands)
    (p q : Nat) (past : List Nat) : Option Outcome := do
  if let some rank := RingRule3Routes.rank? m read p q past then return .early rank
  let (a,b,x,y) ← donors? m read p q past
  return .donors a b (← RingAlkeneDonors.compareHands? (m.atomCount+2) x y hands)

/-- Every partial tetrahedral-hand certificate, including a zero or a named
later rule, survives in any geometry realizing all hands actually supplied. -/
theorem compare_realized {m read hands p q past out} (g : Geometry)
    (realizes : ∀ a b, hands a = some b → readback? g a = some b)
    (ok : compare? m read hands p q past = some out) :
    compare? m read (readback? g) p q past = some out := by
  cases early : RingRule3Routes.rank? m read p q past with
  | some r => simpa only [compare?,early] using ok
  | none =>
    cases compiled : donors? m read p q past with
    | none => simp [compare?,early,compiled] at ok
    | some bundle =>
      obtain ⟨a,b,x,y⟩ := bundle
      cases result : RingAlkeneDonors.compareHands? (m.atomCount+2) x y hands with
      | none => simp [compare?,early,compiled,result] at ok
      | some r =>
        have got := RingAlkeneDonors.compareHands_realized g realizes result
        unfold RingAlkeneDonors.compareTrees? at got
        simpa [compare?,early,compiled,got] using (by
          simpa [compare?,early,compiled,result] using ok : Outcome.donors a b r = out)

/-- On a fixed route the target's own planar reading cannot change a
tetrahedral comparison or its deciding rule. -/
theorem compare_independent (m : RawMolecule) (f g : Reading) (p q : Nat)
    (away : AgreeAway p f g) (hands : RingAlkeneDonors.Hands) (past : List Nat) :
    compare? m f hands p q past = compare? m g hands p q past := by
  have same := observer_independent m f g p (frames m).length [] (fun v hn ht _ => away v hn ht)
  simp only [compare?,RingRule3Routes.rank_independent m f g p q away past,donors?,tiedArms?,rootedKey?,same]

def fromGeometry? (m : RawMolecule) (geom : SpatialConfiguration) (p q : Nat) (past : List Nat) :
    Option Outcome := do
  guard (RingAlkeneConfiguration.supportedWithIsotopes m && m.bondOrder p q == 2 &&
    geom.positions.length == m.atomCount)
  let coord := fun i => geom.positions[i]?
  compare? m (fun f => f.measure coord) (readback? coord) p q past

/-- Whether the first written exterior ligand wins, before and after reflection. -/
abbrev Pattern := Bool × Bool

def pattern? (m : RawMolecule) (geom : SpatialConfiguration) (p q first : Nat)
    (past : List Nat) : Option Pattern := do
  let senior := fun g => (fromGeometry? m g p q past).bind Outcome.senior?
  let reflected := SpatialConfiguration.mk (geom.positions.map CartesianPoint3.reflectX)
  return ((← senior geom) == first,(← senior reflected) == first)

def planar (cis : Bool) (l r : Pattern) : BlueBookP91.Descriptor :=
  let pseudo := (l.1 != l.2) != (r.1 != r.2)
  let z := ((l.1 == r.1) == cis)
  if pseudo then (if z then .seqCis else .seqTrans) else (if z then .capitalZ else .capitalE)

private def combine (cis : Bool) (l r : Option Pattern) : Option BlueBookP91.Descriptor := do
  return planar cis (← l) (← r)

/-- Once the other end and the physical side pairing are fixed, the
descriptor determines both senior-ligand choices at the varying end. -/
theorem planar_cancel :
    (∀ (cis : Bool) (l l' r : Pattern), planar cis l r = planar cis l' r ↔ l = l') ∧
    (∀ (cis : Bool) (l r r' : Pattern), planar cis l r = planar cis l r' ↔ r = r') := by
  decide +kernel

/-- All independent route pairs give the base descriptor exactly when each
endpoint has one pattern. A missing rank on any route also fails this test. -/
theorem all_pairs_iff {α β : Type*} (left : α → Option Pattern) (right : β → Option Pattern)
    (L : α → Prop) (R : β → Prop) (i : α) (j : β) (li : L i) (rj : R j)
    (l r : Pattern) (hi : left i = some l) (hj : right j = some r) (cis : Bool) :
    (∀ x, L x → ∀ y, R y → combine cis (left x) (right y) = some (planar cis l r)) ↔
    (∀ x, L x → left x = some l) ∧ (∀ y, R y → right y = some r) := by
  constructor
  · intro every
    constructor
    · intro x hx
      have h := every x hx j rj
      cases v : left x with
      | none => simp [v,hj,combine] at h
      | some v => simpa [v,hj,combine,planar_cancel.1] using h
    · intro y hy
      have h := every i li y hy
      cases v : right y with
      | none => simp [hi,v,combine] at h
      | some v => simpa [hi,v,combine,planar_cancel.2] using h
  · rintro ⟨sameL,sameR⟩ x hx y hy
    simp [sameL x hx,sameR y hy,combine]

def axisFrame? (m : RawMolecule) (geom : SpatialConfiguration) (p q : Nat) := do
  let (a,b) ← exterior? m p q
  let (c,d) ← exterior? m q p
  let cis ← RingMonoalkeneReport.Exocyclic.cisArm? (fun i => geom.positions[i]?) p q a b c d
  return (a,b,c,d,cis)

/-- The planar geometric descriptor before any ring-size naming omission. -/
def descriptorOnRoutes? (m : RawMolecule) (geom : SpatialConfiguration) (p q : Nat)
    (left right : List Nat) : Option BlueBookP91.Descriptor := do
  let (a,_,c,_,cis) ← axisFrame? m geom p q
  combine cis (pattern? m geom p q a left) (pattern? m geom q p c right)

/-- Side of the selected pair in the given geometry and its reflection. -/
def sides? : BlueBookP91.Descriptor → Option Pattern
  | .capitalZ => some (true,true)
  | .capitalE => some (false,false)
  | .seqCis => some (true,false)
  | .seqTrans => some (false,true)
  | _ => none

private def ofSides : Pattern → BlueBookP91.Descriptor
  | (true,true) => .capitalZ
  | (false,false) => .capitalE
  | (true,false) => .seqCis
  | (false,true) => .seqTrans

/-- Which comparisons change their senior ligand when the ancestry changes. -/
def flips (x y : Pattern) : Pattern := (x.1 != y.1,x.2 != y.2)

/-- Starting a shared construction at opposite ends exchanges the mixed
route pairs. Equal endpoint changes can hide dependence on both ancestries. -/
theorem mixed_agree_iff : ∀ (cis : Bool) (l l' r r' : Pattern),
    planar cis l r' = planar cis l' r ↔ flips l l' = flips r r' := by decide +kernel

/-- The fourth descriptor follows from the other three sides of a
two-by-two table of endpoint histories, including enantiomorphic descriptors. -/
def fourth? (d00 d01 d10 : BlueBookP91.Descriptor) : Option BlueBookP91.Descriptor := do
  return ofSides (flips (flips (← sides? d00) (← sides? d01)) (← sides? d10))

private theorem fourth_planar : ∀ (cis : Bool) (l l' r r' : Pattern),
    fourth? (planar cis l r) (planar cis l r') (planar cis l' r) = some (planar cis l' r') := by
  decide +kernel

/-- Even two matching mixed-root descriptors cannot select an independent-end
descriptor. At the level of endpoint choices, *any* two observed mixed
descriptors and *any* proposed fresh descriptor can coexist. This algebraic
statement does not assert a molecular realization for all the choices. -/
theorem mixed_leave_fresh_free : ∀ (cis : Bool) (fwd rev fresh : Pattern),
    ∃ (l le r re : Pattern), planar cis l re = ofSides fwd ∧
      planar cis le r = ofSides rev ∧ planar cis l r = ofSides fresh := by
  intro cis fwd rev fresh
  let bit := fun (v : Bool) => v == cis
  refine ⟨(true,true),(rev.1 == fresh.1,rev.2 == fresh.2),
    (bit fresh.1,bit fresh.2),(bit fwd.1,bit fwd.2),?_⟩
  rcases fwd with ⟨f,g⟩
  rcases rev with ⟨u,v⟩
  rcases fresh with ⟨x,y⟩
  cases cis <;> cases f <;> cases g <;> cases u <;> cases v <;> cases x <;> cases y <;> decide

/-- Three assigned molecular evaluations force the missing combination to
resolve and determine its complete descriptor for any four supplied routes. -/
theorem fourth_route {m geom p q l l' r r' d00 d01 d10}
    (h00 : descriptorOnRoutes? m geom p q l r = some d00)
    (h01 : descriptorOnRoutes? m geom p q l r' = some d01)
    (h10 : descriptorOnRoutes? m geom p q l' r = some d10) :
    ∃ d11, fourth? d00 d01 d10 = some d11 ∧ descriptorOnRoutes? m geom p q l' r' = some d11 := by
  cases axis : axisFrame? m geom p q with
  | none => simp [descriptorOnRoutes?,axis] at h00
  | some frame =>
    obtain ⟨a,b,c,d,cis⟩ := frame
    simp only [descriptorOnRoutes?,axis] at *
    cases x : pattern? m geom p q a l <;> cases y : pattern? m geom q p c r <;>
      cases x' : pattern? m geom p q a l' <;> cases y' : pattern? m geom q p c r' <;>
        simp_all [combine]
    rw [← h00,← h01,← h10]
    exact fourth_planar ..

private def uniformPattern (m : RawMolecule) (allowed : List Nat) (p a b : Nat)
    (read : List Nat → Option Pattern) (value : Pattern) : Bool :=
  (findFailingRoute m allowed p a b (fun _ => false) (fun past => read past = some value) []).isNone

private theorem uniformPattern_iff (m : RawMolecule) (allowed : List Nat) (p a b : Nat)
    (read : List Nat → Option Pattern) (value : Pattern) :
    uniformPattern m allowed p a b read value = true ↔
      ∀ past, IsRoute m allowed p a b past → read past = some value := by
  let test := fun past => read past = some value
  have spec := findFailingRoute_spec (m := m) (allowed := allowed) (p := p) (a := a) (c := b)
    (fun _ => false) test (by simp) [] (by simp [IsRoute])
  cases out : findFailingRoute m allowed p a b (fun _ => false) test [] with
  | none =>
    rw [out] at spec
    exact iff_of_true (by change (findFailingRoute m allowed p a b (fun _ => false) test []).isNone = true; rw [out]; rfl) (fun v hv => spec v hv List.nil_suffix)
  | some v =>
    rw [out] at spec
    exact iff_of_false (by change ¬ (findFailingRoute m allowed p a b (fun _ => false) test []).isNone = true; rw [out]; simp)
      (fun all => spec.2.2 (all v spec.1))

/-- Two single-end searches certify the descriptor for the entire Cartesian
product of the permitted histories. Every route must resolve in both geometries. -/
def uniformDescriptor? (m : RawMolecule) (geom : SpatialConfiguration) (p q : Nat)
    (allowedL allowedR : List Nat) : Option BlueBookP91.Descriptor := do
  let (a,b,c,d,cis) ← axisFrame? m geom p q
  let left := pattern? m geom p q a
  let right := pattern? m geom q p c
  let l ← left []
  let r ← right []
  guard (uniformPattern m allowedL p a b left l && uniformPattern m allowedR q c d right r)
  return planar cis l r

/-- Exactness for a nondegenerate physical axis, including all refusals on
either end. The two route sets may be chosen independently. -/
theorem uniformDescriptor_iff {m geom p q a b c d cis} (L R : List Nat) (desc : BlueBookP91.Descriptor)
    (axis : axisFrame? m geom p q = some (a,b,c,d,cis)) :
    uniformDescriptor? m geom p q L R = some desc ↔
    ∀ left, IsRoute m L p a b left → ∀ right, IsRoute m R q c d right →
      descriptorOnRoutes? m geom p q left right = some desc := by
  let left := pattern? m geom p q a
  let right := pattern? m geom q p c
  have l0 : IsRoute m L p a b [] := by simp [IsRoute]
  have r0 : IsRoute m R q c d [] := by simp [IsRoute]
  simp only [uniformDescriptor?,descriptorOnRoutes?,axis,Option.pure_def]
  change (do let l ← left []; let r ← right []
             guard (uniformPattern m L p a b left l && uniformPattern m R q c d right r)
             pure (planar cis l r)) = some desc ↔
    ∀ x, IsRoute m L p a b x → ∀ y, IsRoute m R q c d y → combine cis (left x) (right y) = some desc
  cases hl : left [] with
  | none => exact iff_of_false (by simp) (fun all => by simpa [hl,combine] using all [] l0 [] r0)
  | some l =>
    cases hr : right [] with
    | none => exact iff_of_false (by simp) (fun all => by simpa [hl,hr,combine] using all [] l0 [] r0)
    | some r =>
      have exactPair := all_pairs_iff left right _ _ [] [] l0 r0 l r hl hr cis
      change ((guard ((uniformPattern m L p a b left l && uniformPattern m R q c d right r) = true) :
        Option Unit).bind fun _ => some (planar cis l r)) = some desc ↔ _
      by_cases stable : (uniformPattern m L p a b left l && uniformPattern m R q c d right r) = true
      · have both := Bool.and_eq_true_iff.mp stable
        have all := exactPair.mpr ⟨(uniformPattern_iff ..).mp both.1,(uniformPattern_iff ..).mp both.2⟩
        have accept : (guard ((uniformPattern m L p a b left l && uniformPattern m R q c d right r) = true) :
          Option Unit) = some () := if_pos stable
        rw [accept]
        change (some (planar cis l r) = some desc) ↔ _
        rw [Option.some.injEq]
        constructor
        · rintro rfl; exact all
        · intro h; simpa [hl,hr,combine] using h [] l0 [] r0
      · have refuse : (guard ((uniformPattern m L p a b left l && uniformPattern m R q c d right r) = true) :
          Option Unit) = none := if_neg stable
        rw [refuse]
        apply iff_of_false (by simp)
        intro all
        have val : planar cis l r = desc := by simpa [hl,hr,combine] using all [] l0 [] r0
        subst desc
        obtain ⟨sameL,sameR⟩ := exactPair.mp all
        exact stable (Bool.and_eq_true_iff.mpr ⟨(uniformPattern_iff ..).mpr sameL,(uniformPattern_iff ..).mpr sameR⟩)

/-- Search all extensions of the prescribed ancestry for a failed rank.
The returned route can be inspected for its deciding rule, tie or refusal. -/
def failure? (m : RawMolecule) (geom : SpatialConfiguration) (allowed base : List Nat)
    (p q a b : Nat) : Option (List Nat) :=
  findFailingRoute m allowed p a b (fun _ => false)
    (fun past => (fromGeometry? m geom p q past).bind Outcome.senior? = some a) base

theorem failure_spec {m geom allowed base p q a b}
    (legal : IsRoute m allowed p a b base) :
    match failure? m geom allowed base p q a b with
    | some past => IsRoute m allowed p a b past ∧ base <:+ past ∧
      (fromGeometry? m geom p q past).bind Outcome.senior? ≠ some a
    | none => ∀ past, IsRoute m allowed p a b past → base <:+ past →
      (fromGeometry? m geom p q past).bind Outcome.senior? = some a := by
  exact findFailingRoute_spec _ _ (by simp) base legal

end TetraStereo.Engine.RingDonorRoutes
assert_kernel_only TetraStereo.Engine.RingDonorRoutes.tiedArms_evidence
assert_kernel_only TetraStereo.Engine.RingDonorRoutes.compare_realized
assert_kernel_only TetraStereo.Engine.RingDonorRoutes.compare_independent
assert_kernel_only TetraStereo.Engine.RingDonorRoutes.failure_spec
assert_kernel_only TetraStereo.Engine.RingDonorRoutes.all_pairs_iff
assert_kernel_only TetraStereo.Engine.RingDonorRoutes.uniformDescriptor_iff
assert_kernel_only TetraStereo.Engine.RingDonorRoutes.mixed_agree_iff
assert_kernel_only TetraStereo.Engine.RingDonorRoutes.fourth_route
assert_kernel_only TetraStereo.Engine.RingDonorRoutes.mixed_leave_fresh_free
