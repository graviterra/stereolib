import TetraStereo.Engine.RingOximeLikePair

/-! A geometry-independent Rule 4b certificate for an oxime with ambiguous
closure-origin orders. The main and attachment orders come from the raw
imine-rooted paths. The certificate checks the remaining physical hands. -/
namespace TetraStereo.Engine.RingOximeClosureFamily
open OneCenter RawMolecule RingAlkeneAuxiliary RingAlkeneDonors RingOximeClosureChoices
open RingOximeLikePair (checked decision comparison reflection)
open LocalizedGenericMarkedRecalculation (Geometry readback? mirror)
open private treeRows from TetraStereo.Engine.RingOximeLikePair
open private coreTree? saturatedArmKey? from TetraStereo.Engine.RingAlkeneAuxiliary
open private faceSkeleton? trace? from TetraStereo.Engine.RingMonoalkeneReport

private def rows? (m : RawMolecule) (root first second : Nat) (main near : List Nat) (v : CanonicalSourceTree) :
    Option (List (List Nat)) := do
  let l ← arm? m root first v .construction
  let l' ← arm? m root first v .auxiliary
  let r ← arm? m root second v .construction
  let r' ← arm? m root second v .auxiliary
  let left := variants l l'
  let right := variants r r'
  let rows := (([l,l',r,r'].flatMap (treeRows true)).eraseDups).filter
    (fun row => row != main.mergeSort && row != near.mergeSort)
  guard (!left.isEmpty && !right.isEmpty &&
    left.all fun x => right.all fun y => checked (m.atomCount+2) ⟨first,second,x,y⟩ main near rows)
  return rows

structure Certificate where
  first : Nat
  second : Nat
  main : List Nat
  near : List Nat
  remaining : List (List Nat)

def check? (m : RawMolecule) (i n : Nat) : Option Certificate := do
  let (f,_) ← faceSkeleton? m i n
  let left ← saturatedArmKey? m i f.nearA
  let right ← saturatedArmKey? m i f.nearB
  guard (compareCanonicalBranchKeys? left right == some .eq)
  let (out,_) ← trace? m m.atomCount i f.nearA
  let (stem,entry) ← trace? m m.atomCount f.center f.alkyl
  let path := out ++ [f.center]
  let main ← invariantDonorOrder? m i path [(i,n)]
  let near ← invariantDonorOrder? m i (path ++ stem ++ [entry]) [(i,n)]
  let tree ← coreTree? m i [(i,n)]
  let rows ← RingCoreCopies.projectionConsensus? [(i,n)] tree (rows? m i f.nearA f.nearB main near)
  return ⟨f.nearA,f.nearB,main,near,rows⟩

open private common? profiles? decideBoth? from TetraStereo.Engine.RingOximeClosureChoices
open private profile? from TetraStereo.Engine.RingAlkeneDonors

private theorem common_of_all {α β : Type} [DecidableEq β] {xs : List α} {read : α → Option β} {v}
    {x} (member : x ∈ xs) (all : ∀ t ∈ xs, read t = some v) : common? xs read = some v := by
  cases xs with
  | nil => simp at member
  | cons a as =>
    have ha := all a (by simp)
    have tail : ∀ t ∈ as, read t = some v := fun t ht => all t (List.mem_cons_of_mem _ ht)
    simp [common?,ha]
    unfold guard
    rw [if_pos tail]
    rfl

private theorem pair_profiles {d g x y a b} (one : compareTrees? d x y g = some a)
    (two : compareTrees? d x y (mirror g) = some b) :
    ∃ l r, profiles? d g x = some l ∧ profiles? d g y = some r ∧ decideBoth? l r = some (a,b) := by
  unfold compareTrees? compareHands? at one two
  obtain ⟨l,hl,one⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨r,hr,one⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨l',hl',two⟩ := Option.bind_eq_some_iff.mp two
  obtain ⟨r',hr',two⟩ := Option.bind_eq_some_iff.mp two
  exact ⟨(l,l'),(r,r'),by simp [profiles?,hl,hl'],by simp [profiles?,hr,hr'],by simp [decideBoth?,one,two]⟩

private theorem nonempty_member {α : Type} {xs : List α} (h : xs.isEmpty = false) : ∃ x, x ∈ xs := by
  cases xs <;> simp_all

private theorem mixed_complete {d g l l' r r' a b}
    (ls : (variants l l').isEmpty = false) (rs : (variants r r').isEmpty = false)
    (all : ∀ x ∈ variants l l', ∀ y ∈ variants r r',
      compareTrees? d x y g = some a ∧ compareTrees? d x y (mirror g) = some b) :
    mixed? d g l l' r r' = some (a,b) := by
  obtain ⟨x,hx⟩ := nonempty_member ls
  obtain ⟨y,hy⟩ := nonempty_member rs
  have profiles {x y} (lx : x ∈ variants l l') (ry : y ∈ variants r r') :=
    pair_profiles (all x lx y ry).1 (all x lx y ry).2
  obtain ⟨us,hu⟩ := CertifiedLocalizedCIPInput.mapM_total_of_forall_exists (profiles? d g) (variants l l') (by
    intro t ht
    obtain ⟨u,_,h,_,_⟩ := profiles ht hy
    exact ⟨u,h⟩)
  obtain ⟨vs,hv⟩ := CertifiedLocalizedCIPInput.mapM_total_of_forall_exists (profiles? d g) (variants r r') (by
    intro t ht
    obtain ⟨_,v,_,h,_⟩ := profiles hx ht
    exact ⟨v,h⟩)
  obtain ⟨_,ux,_⟩ := RingRetainedReferenceGroup.forInput hu hx
  obtain ⟨_,vy,_⟩ := RingRetainedReferenceGroup.forInput hv hy
  simp only [mixed?,hu,hv]
  apply common_of_all ux
  intro u um
  apply common_of_all vy
  intro v vm
  obtain ⟨t,tm,ht⟩ := RingRetainedUnitPass.forOutput hu um
  obtain ⟨s,sm,hs⟩ := RingRetainedUnitPass.forOutput hv vm
  obtain ⟨w,z,hw,hz,cmp⟩ := profiles tm sm
  rw [ht] at hw
  rw [hs] at hz
  cases hw; cases hz
  exact cmp

/-- The complete signed decision on every geometry measuring the required
frames, every imine-copy projection, and every independently selected
construction- or auxiliary-root order at a previously unresolved site. -/
theorem all_geometries {m i n c} (accepted : check? m i n = some c) :
    ∃ tree, coreTree? m i [(i,n)] = some tree ∧ ∀ chosen, chosen.Sublist [(i,n)] →
      let v := RingCoreCopies.project (RingCoreCopies.joins [(i,n)]) (RingCoreCopies.joins chosen) tree
      ∃ l l' r r', arm? m i c.first v .construction = some l ∧ arm? m i c.first v .auxiliary = some l' ∧
        arm? m i c.second v .construction = some r ∧ arm? m i c.second v .auxiliary = some r' ∧
        (variants l l').isEmpty = false ∧ (variants r r').isEmpty = false ∧
        ∀ (g : Geometry) a b,
          readback? g c.main = some a → readback? g c.near = some b →
          (∀ row ∈ c.remaining, (readback? g row).isSome) →
          view? m i c.first c.second g v = some (decision a b,decision a b) ∧
          ∀ x y, Mix l l' x → Mix r r' y →
          compareTrees? (m.atomCount+2) x y g = some (decision a b) ∧
          compareTrees? (m.atomCount+2) x y (mirror g) = some (decision a b) := by
  unfold check? at accepted
  obtain ⟨⟨f,_⟩,_,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  iterate 3 obtain ⟨_,_,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  iterate 2 obtain ⟨⟨_,_⟩,_,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  iterate 2 obtain ⟨_,_,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨tree,root,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨rows,all,out⟩ := Option.bind_eq_some_iff.mp accepted
  cases out
  refine ⟨tree,root,?_⟩
  intro chosen sub
  have hit := (RingCoreCopies.projectionConsensus_iff ..).mp all chosen sub
  unfold rows? at hit
  obtain ⟨l,hl,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨l',hl',hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨r',hr',hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,pass,out⟩ := Option.bind_eq_some_iff.mp hit
  cases out
  unfold guard at pass
  split at pass
  next test =>
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at test
    refine ⟨l,l',r,r',hl,hl',hr,hr',test.1.1,test.1.2,?_⟩
    intro g a b hm he ready
    have native (x) (hx : x ∈ variants l l') (y) (hy : y ∈ variants r r') :=
      And.intro (comparison (test.2 x hx y hy) g hm he ready) (reflection (test.2 x hx y hy) g hm he ready)
    constructor
    · simpa only [view?,hl,hl',hr,hr',Option.bind_some] using mixed_complete test.1.1 test.1.2 native
    · exact fun _ _ hx hy => native _ hx.mem _ hy.mem
  next => contradiction

/-- The same graph certificate predicts the output of the molecular closure
reader itself on every geometry with the listed nonflat ligand frames. -/
theorem raw_agrees {m i n c} (accepted : check? m i n = some c)
    (g : Geometry) {a b} (hm : readback? g c.main = some a) (he : readback? g c.near = some b)
    (ready : ∀ row ∈ c.remaining, (readback? g row).isSome) :
    raw? m i n c.first c.second g = some (decision a b,decision a b) := by
  obtain ⟨tree,root,every⟩ := all_geometries accepted
  have all := (RingCoreCopies.projectionConsensus_iff [(i,n)] tree (view? m i c.first c.second g) _).mpr (by
    intro chosen sub
    obtain ⟨_,_,_,_,_,_,_,_,_,_,law⟩ := every chosen sub
    exact (law g a b hm he ready).1)
  unfold check? at accepted
  obtain ⟨⟨f,_⟩,_,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨left,hl,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨right,hr,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_,tie,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  iterate 2 obtain ⟨⟨_,_⟩,_,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  iterate 4 obtain ⟨_,_,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  cases accepted
  have equal : compareCanonicalBranchKeys? left right = some .eq := by simpa [guard] using tie
  simpa [raw?,hl,hr,equal,root] using all

open private compile? from TetraStereo.Engine.RingCyclicOxime
open private ordinary? extended? pair? RingOximeLikePair.rows? from TetraStereo.Engine.RingOximeLikePair
open private side? pairing? from TetraStereo.Engine.RingMonoalkeneReport

structure Joint (m : RawMolecule) (i n : Nat) where
  table : Certificate
  frame : RingCyclicOxime.Frame
  certified : check? m i n = some table
  compiled : compile? m i n (fun _ _ _ _ => some []) = some frame
  ready : m.atomZAt i ≠ 7 ∧ (m.atoms.all fun a => a.tetrahedral?.isNone) = true ∧
    (RingCyclicOxime.frame? m i n).isNone = true ∧ (compile? m i n RingOximeLikePair.rows?).isNone = true ∧
    (pair? m i n frame.first frame.second).isNone = true ∧ table.first = frame.first ∧ table.second = frame.second

/-- Check once that the public dispatcher takes the closure-consensus branch
for this graph. All remaining hypotheses of the public law are measurements. -/
def joint? (m : RawMolecule) (i n : Nat) : Option (Joint m i n) := do
  let ⟨c,table⟩ ← (check? m i n).attach
  let ⟨f,frame⟩ ← (compile? m i n (fun _ _ _ _ => some [])).attach
  if h : m.atomZAt i ≠ 7 ∧ (m.atoms.all fun a => a.tetrahedral?.isNone) = true ∧
      (RingCyclicOxime.frame? m i n).isNone = true ∧ (compile? m i n RingOximeLikePair.rows?).isNone = true ∧
      (pair? m i n f.first f.second).isNone = true ∧ c.first = f.first ∧ c.second = f.second then
    return ⟨c,f,table,frame,h⟩
  else none

theorem Joint.public_report {m i n} (j : Joint m i n) (cfg : SpatialConfiguration)
    (length : cfg.positions.length = m.atomCount) {a b x y cis atom}
    (hm : readback? (fun k => cfg.positions[k]?) j.table.main = some a)
    (he : readback? (fun k => cfg.positions[k]?) j.table.near = some b)
    (rest : ∀ row ∈ j.table.remaining, (readback? (fun k => cfg.positions[k]?) row).isSome)
    (hx : side? (fun k => cfg.positions[k]?) i n j.frame.first j.frame.oxygen = some x)
    (hy : side? (fun k => cfg.positions[k]?) i n j.frame.second j.frame.oxygen = some y)
    (side : pairing? x (-x) y (-y) = some cis)
    (hand : RingDonorGeometry.stableHand? m (fun k => cfg.positions[k]?) 0
      (if cis then j.frame.orders.besideFirst else j.frame.orders.besideSecond) = some atom) :
    RingOximeLikePair.fromRaw? m cfg i n = some ⟨j.frame.center,.alkene (if (a == b) == cis then .Z else .E),atom⟩ := by
  obtain ⟨carbon,tags,hf,ho,hp,first,second⟩ := j.ready
  have noFrame := Option.isNone_iff_eq_none.mp hf
  have noOrder := Option.isNone_iff_eq_none.mp ho
  have noPair := Option.isNone_iff_eq_none.mp hp
  have same := raw_agrees j.certified _ hm he rest
  rw [first,second] at same
  have bond : RingOximeLikePair.measuredBond? (decision a b) (decision a b) cis =
      some (.alkene (if (a == b) == cis then .Z else .E)) := by
    cases a <;> cases b <;> cases cis <;> rfl
  simp [RingOximeLikePair.fromRaw?,noFrame,carbon,extended?,ordinary?,noOrder,
    RingOximeLikePair.measured?,length,tags,j.compiled,RingOximeLikePair.readings?,noPair,same,hx,hy,side,bond,hand]

end TetraStereo.Engine.RingOximeClosureFamily
assert_kernel_only TetraStereo.Engine.RingOximeClosureFamily.all_geometries
assert_kernel_only TetraStereo.Engine.RingOximeClosureFamily.raw_agrees
assert_kernel_only TetraStereo.Engine.RingOximeClosureFamily.Joint.public_report
