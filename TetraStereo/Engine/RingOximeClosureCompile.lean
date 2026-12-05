import TetraStereo.Engine.RingOximeClosureClasses

/-! Partial evaluation of the oxime donor-tree compiler across closure policies. -/
namespace TetraStereo.Engine.RingOximeClosureCompile
open OneCenter RawMolecule RingAlkeneAuxiliary RingAlkeneDonors
open RingOximeClosureOrbits (Path)
open RingAuxiliaryClosureChoice (Metric)
open private source children cut DonorBranch DonorBranch.mk DonorBranch.head DonorBranch.full DonorBranch.tree donorBranch? compileDonorArm? from TetraStereo.Engine.RingAlkeneAuxiliary

open Rule1bRepresentedProfileFidelity (representedRule1bObservation)

abbrev Policy := Path → Option Metric
abbrev Key := CanonicalRule3Key
abbrev DonorTree := RingAlkeneDonors.Tree

private structure Branch where
  head : Key
  full : Key
  emit : Policy → Option DonorTree

private def instantiate (p : Policy) (b : Branch) : Option DonorBranch := do
  return DonorBranch.mk b.head b.full (← b.emit p)

private def rank (keys : List Key) (key : Key) :=
  keys.countP fun other => compareCanonicalRule3Keys other key == .lt

private structure Frame where
  path : Path
  construction : Option Site
  auxiliary : Option Site

private def Frame.read (f : Frame) (p : Policy) : Option Site := do
  let x ← f.construction
  let y ← f.auxiliary
  if x == y then return x
  match ← p f.path with
  | .construction => return x
  | .auxiliary => return y

private def frames (m : RawMolecule) (i : Nat) (v t : CanonicalSourceTree) : Frame :=
  ⟨(source t).history.reverse, RingOximeClosureChoices.site? m i v t .construction,
    RingOximeClosureChoices.site? m i v t .auxiliary⟩

/-- Each edge retains both native sibling ranks. The occurrence's two
candidate frames and their possible failures are captured once. -/
@[noinline] private def packed (root : CanonicalBranchKey) (frame : Frame) (cs : List Branch) : Branch :=
  let hs := cs.map Branch.head
  let fs := cs.map Branch.full
  let rows := cs.map fun c => (rank hs c.head,rank fs c.full,c.emit)
  ⟨assembleCanonicalRule3Key root none [],
   assembleCanonicalRule3Key root none (sortCanonicalRule3Keys fs),
   fun p => do
     let kids ← rows.mapM fun (h,f,emit) => do return (h,f,← emit p)
     return .node (← frame.read p) (.ofList kids)⟩

private def stage? (m : RawMolecule) (frame : CanonicalSourceTree → Frame) :
    Nat → CanonicalSourceTree → Option Branch
  | 0,_ => none
  | d+1,t => do
    let cs ← (children t).mapM (stage? m frame d)
    let root ← m.canonicalRootKeyAuthoritativeWithRule1b? representedRule1bObservation (source t) true
    return packed root (frame t) cs

private theorem mapM_then {α β γ : Type} (xs : List α) (f : α → Option β) (g : β → Option γ) :
    (xs.mapM f >>= (·.mapM g)) = xs.mapM (fun x => f x >>= g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons]
    cases ha : f a with
    | none => simp
    | some b =>
      cases hb : g b <;> cases ht : xs.mapM f <;>
        simp [hb,ht,List.mapM_cons] at ih ⊢ <;> simp [← ih]

private theorem rows_eq (hs fs : List Key) (cs : List Branch) (p : Policy) :
    ((cs.map fun c => (rank hs c.head,rank fs c.full,c.emit)).mapM
      (fun (h,f,emit) => do return (h,f,← emit p))) =
    (cs.mapM (instantiate p)).map (fun bs => bs.map fun c => (rank hs (DonorBranch.head c),rank fs (DonorBranch.full c),DonorBranch.tree c)) := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    cases h : a.emit p <;> cases t : cs.mapM (instantiate p) <;>
      simp_all [List.mapM_cons,instantiate]

private theorem same_keys {cs : List Branch} {bs : List DonorBranch} {p : Policy} (h : cs.mapM (instantiate p) = some bs) :
    cs.map Branch.head = bs.map DonorBranch.head ∧ cs.map Branch.full = bs.map DonorBranch.full := by
  induction cs generalizing bs with
  | nil => simp_all
  | cons a cs ih =>
    cases ha : a.emit p <;> cases ht : cs.mapM (instantiate p) <;>
      simp [List.mapM_cons,instantiate,ha,ht] at h
    subst bs
    simp [ih ht]

private theorem packed_eq (root : CanonicalBranchKey) (cs : List Branch) (frame : Frame) (p : Policy) :
    instantiate p (packed root frame cs) = (do
      let bs ← cs.mapM (instantiate p)
      let site ← frame.read p
      let ord := fun (key : DonorBranch → Key) (c : DonorBranch) =>
        bs.countP fun other => compareCanonicalRule3Keys (key other) (key c) == .lt
      let kids := bs.map fun c => (ord DonorBranch.head c,ord DonorBranch.full c,DonorBranch.tree c)
      return DonorBranch.mk (assembleCanonicalRule3Key root none [])
        (assembleCanonicalRule3Key root none (sortCanonicalRule3Keys (bs.map DonorBranch.full)))
        (.node site (.ofList kids))) := by
  simp only [instantiate,packed,rows_eq]
  cases h : cs.mapM (instantiate p) with
  | none => simp
  | some bs =>
    obtain ⟨heads,full⟩ := same_keys h
    cases q : frame.read p <;> simp [heads,full,rank,List.countP_map,Function.comp_def]

private theorem stage_eq (m : RawMolecule) (frame : CanonicalSourceTree → Frame) (p : Policy)
    (d : Nat) (back t : CanonicalSourceTree) :
    (stage? m frame d t >>= instantiate p) =
      donorBranch? m (fun _ _ _ => some none) (fun t _ => (frame t).read p) d back t none := by
  induction d generalizing back t with
  | zero => rfl
  | succ d ih =>
    have kids : ((children t).mapM (stage? m frame d) >>= (·.mapM (instantiate p))) =
        (children t).mapM (fun c => donorBranch? m (fun _ _ _ => some none) (fun t _ => (frame t).read p)
          d (cut t c (some back)) c none) := by
      rw [mapM_then]
      exact congrArg (fun f => (children t).mapM f) (funext fun c => ih (cut t c (some back)) c)
    simp only [stage?,donorBranch?]
    cases hc : (children t).mapM (stage? m frame d) <;>
      cases hr : m.canonicalRootKeyAuthoritativeWithRule1b? representedRule1bObservation (source t) true <;>
      simp [hc] at kids ⊢ <;> simp [← kids,packed_eq]

open LocalizedGenericMarkedRecalculation (Geometry mirror)
open RingOximeClosureChoices (Reading)
open private saturatedArmKey? coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary

private def arm? (m : RawMolecule) (i ray : Nat) (v : CanonicalSourceTree) : Option Branch := do
  let [t] := (children v).filter (fun t => (source t).atom == ray && !(source t).forcedLeaf) | none
  stage? m (frames m i v) (m.atomCount+2) t

private theorem arm_eq (m : RawMolecule) (i ray : Nat) (v : CanonicalSourceTree) (p : Policy) :
    (arm? m i ray v >>= (fun b => b.emit p)) =
      compileDonorArm? m v (fun _ _ _ => some none) ray (fun t _ => (frames m i v t).read p) := by
  unfold arm? compileDonorArm?
  generalize (children v).filter (fun t => (source t).atom == ray && !(source t).forcedLeaf) = ts
  cases ts with
  | nil => rfl
  | cons t rest =>
    cases rest with
    | cons => rfl
    | nil =>
      simp only
      rw [← stage_eq]
      cases stage? m (frames m i v) (m.atomCount+2) t with
      | none => rfl
      | some b => cases q : b.emit p <;> simp [instantiate,q]

private structure View where
  left : Option Branch
  right : Option Branch

private def view (m : RawMolecule) (i l r : Nat) (v : CanonicalSourceTree) : View :=
  ⟨arm? m i l v,arm? m i r v⟩

private def View.read (v : View) (depth : Nat) (g : Geometry) (pol : Policy) : Option Reading := do
  let l ← v.left >>= (fun b => b.emit pol)
  let r ← v.right >>= (fun b => b.emit pol)
  return (← compareTrees? depth l r g, ← compareTrees? depth l r (mirror g))

private theorem view_eq (m : RawMolecule) (i l r : Nat) (g : Geometry) (v : CanonicalSourceTree) (pol : Policy) :
    (view m i l r v).read (m.atomCount+2) g pol = RingOximeClosureOrbits.readView? m i l r g v pol := by
  unfold View.read view
  simp only [arm_eq]
  rfl

private def agree? (x y : Option Reading) : Option Reading := do
  let a ← x
  guard (y == some a)
  return a

private theorem single_projection (e : Nat × Nat) (t : CanonicalSourceTree) (read : CanonicalSourceTree → Option Reading) :
    let proj := fun s => RingCoreCopies.project (RingCoreCopies.joins [e]) (RingCoreCopies.joins s) t
    agree? (read (proj [])) (read (proj [e])) = RingCoreCopies.projectionConsensus? [e] t read := by
  dsimp only
  apply Option.ext
  intro k
  rw [RingCoreCopies.projectionConsensus_iff]
  simp [agree?,Option.bind_eq_some_iff,guard]

/-- The two copy projections, with all four arms in their native sibling order. -/
private structure Core where
  removed : View
  retained : View

private def core? (m : RawMolecule) (i n l r : Nat) : Option Core := do
  guard (m.atoms.all (fun a => a.tetrahedral?.isNone) &&
    (m.bonds.map RawBond.edgeKey).Nodup && m.bonds.all fun b =>
      b.source < m.atomCount && b.target < m.atomCount && b.source != b.target &&
        (b.kind == .single || b.kind == .double))
  let a ← saturatedArmKey? m i l
  let b ← saturatedArmKey? m i r
  guard (compareCanonicalBranchKeys? a b == some .eq)
  let tree ← coreTree? m i [(i,n)]
  let proj := fun s => RingCoreCopies.project (RingCoreCopies.joins [(i,n)]) (RingCoreCopies.joins s) tree
  return ⟨view m i l r (proj []),view m i l r (proj [(i,n)])⟩

private def readCore (core : Option Core) (d : Nat) (g : Geometry) (p : Policy) :=
  core >>= fun c => agree? (c.removed.read d g p) (c.retained.read d g p)

private theorem core_eq (m : RawMolecule) (i n l r : Nat) (g : Geometry) (pol : Policy) :
    readCore (core? m i n l r) (m.atomCount+2) g pol = RingOximeClosureOrbits.readRaw? m i n l r g pol := by
  simp only [readCore,core?,RingOximeClosureOrbits.readRaw?,bind_assoc,pure_bind,view_eq,← single_projection]

/-- Reuse the same compiled molecular structure across all orbit choices. -/
def raw? (m : RawMolecule) (i n l r : Nat) (g : Geometry) : Option Reading := do
  let part ← RingOximeClosureClasses.prepare? m i n l r
  let cached := core? m i n l r
  RingOximeClosureClasses.consensus? part.blocks (readCore cached (m.atomCount+2) g)

theorem raw_eq (m : RawMolecule) (i n l r : Nat) (g : Geometry) :
    raw? m i n l r g = RingOximeClosureClasses.raw? m i n l r g := by
  have readers := funext (core_eq m i n l r g)
  simp only [raw?,RingOximeClosureClasses.raw?,readers]

open private compile? from TetraStereo.Engine.RingCyclicOxime
open private side? pairing? from TetraStereo.Engine.RingMonoalkeneReport

/-- Prepare all graph-dependent comparisons once. The returned reader accepts
new geometries only for the same raw atom ordering. -/
def prepare? (m : RawMolecule) (u v : Nat) : Option (SpatialConfiguration → Option RingOximeLikePair.Report) := do
  let (i,n) := if m.atomZAt u == 7 then (v,u) else (u,v)
  let f ← compile? m i n (fun _ _ _ _ => some [])
  let part ← RingOximeClosureClasses.prepare? m i n f.first f.second
  let cached := core? m i n f.first f.second
  return fun cfg => do
    guard (cfg.positions.length == m.atomCount)
    let g := fun j => cfg.positions[j]?
    let (a,b) ← RingOximeClosureClasses.consensus? part.blocks (readCore cached (m.atomCount+2) g)
    let x ← side? g i n f.first f.oxygen
    let y ← side? g i n f.second f.oxygen
    let cis ← pairing? x (-x) y (-y)
    let bond ← RingOximeLikePair.measuredBond? a b cis
    let atom ← RingDonorGeometry.stableHand? m g 0 (if cis then f.orders.besideFirst else f.orders.besideSecond)
    return ⟨f.center,bond,atom⟩

def configuration? (m : RawMolecule) (cfg : SpatialConfiguration) (u v : Nat) :=
  (prepare? m u v).bind fun read => read cfg

theorem configuration_eq (m : RawMolecule) (cfg : SpatialConfiguration) (u v : Nat) :
    configuration? m cfg u v = RingOximeClosureClasses.configuration? m cfg u v := by
  have readers (i n l r) (g : Geometry) := funext (core_eq m i n l r g)
  unfold configuration? prepare? RingOximeClosureClasses.configuration? RingOximeClosureClasses.raw?
  by_cases nitrogen : m.atomZAt u = 7 <;> by_cases size : cfg.positions.length = m.atomCount <;>
    simp [nitrogen,size,Option.bind_assoc,readers]

theorem prepared_eq {m u v read} (hit : prepare? m u v = some read) (cfg : SpatialConfiguration) :
    read cfg = RingOximeClosureClasses.configuration? m cfg u v := by
  simpa [configuration?,hit] using configuration_eq m cfg u v

end TetraStereo.Engine.RingOximeClosureCompile
assert_kernel_only TetraStereo.Engine.RingOximeClosureCompile.configuration_eq
assert_kernel_only TetraStereo.Engine.RingOximeClosureCompile.raw_eq
assert_kernel_only TetraStereo.Engine.RingOximeClosureCompile.prepared_eq
