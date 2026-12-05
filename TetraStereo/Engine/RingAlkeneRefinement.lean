import TetraStereo.Engine.RingAlkeneSphereAudit
import TetraStereo.Engine.RingMixedLigandOrder

/-! Rebuild complete ligand keys with a chosen tie breaker at every fork.
Strict Rule 1a readings survive every such refinement of the same digraph. -/
namespace TetraStereo.Engine.RingAlkeneRefinement
open OneCenter RawMolecule RingRationalLigand RingAlkeneSphereAudit
open private before project stack singleton assemble_projection instTransCmpTableCompareTable
  from TetraStereo.Engine.RingRationalLigand
open private label? from TetraStereo.Engine.RingCompleteAtomicRows
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)

abbrev Later := CanonicalBranchKey → CanonicalBranchKey → Ordering
private local instance tableTrans : Std.TransCmp compareTable := instTransCmpTableCompareTable
private local instance : IsTrans Table before := ⟨fun _ _ _ => Std.TransCmp.isGE_trans (cmp := compareTable)⟩
private local instance : Std.Total before := by
  constructor
  intro a b
  unfold before
  rw [Std.OrientedCmp.eq_swap (cmp := compareTable) (a := b) (b := a)]
  cases compareTable a b <;> decide
private local instance : Std.Antisymm before := by
  constructor
  intro a b ab ba
  apply (compareSparseCanonicalLayers_rat_eq_iff a b).mp
  apply Ordering.eq_eq_of_isGE_of_isGE_swap ab
  exact Std.OrientedCmp.eq_swap (cmp := compareTable) (a := b) (b := a) ▸ ba

def order (late : Later) (a b : CanonicalBranchKey) :=
  (compareTable (project a) (project b)).then (late a b)

private abbrev first (late : Later) (a b : CanonicalBranchKey) := (order late a b).isGE = true

private theorem insert_sorted (late : Later) (a : CanonicalBranchKey) (xs : List CanonicalBranchKey)
    (hs : xs.Pairwise fun x y => before (project x) (project y)) :
    (xs.orderedInsert (first late) a).Pairwise fun x y => before (project x) (project y) := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨pre,tail⟩ := List.pairwise_cons.mp hs
    rw [List.orderedInsert_cons]
    split
    · rename_i yes
      have ab : before (project a) (project b) := by
        cases h : compareTable (project a) (project b) <;> simp_all [before,first,order]
      exact List.pairwise_cons.mpr ⟨fun x m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact ab
        · exact Std.TransCmp.isGE_trans (cmp := compareTable) ab (pre x m),hs⟩
    · rename_i no
      have ba : before (project b) (project a) := by
        unfold before
        rw [Std.OrientedCmp.eq_swap (cmp := compareTable) (a := project b) (b := project a)]
        cases h : compareTable (project a) (project b) <;> simp_all [first,order]
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih tail⟩
      intro x mem
      rcases List.mem_cons.mp ((List.perm_orderedInsert (first late) a bs).mem_iff.mp mem) with rfl | mem
      · exact ba
      · exact pre x mem

private theorem sorted (late : Later) (ks : List CanonicalBranchKey) :
    (ks.insertionSort (first late)).map project = (ks.map project).insertionSort before := by
  have h : (ks.insertionSort (first late)).Pairwise fun x y => before (project x) (project y) := by
    induction ks with
    | nil => simp
    | cons k ks ih => exact insert_sorted late k _ ih
  apply List.Perm.eq_of_pairwise' (r := before) (h.map _ (fun _ _ => id)) (List.pairwise_insertionSort ..)
  exact ((List.perm_insertionSort ..).map project).trans (List.perm_insertionSort ..).symm

/-- The recursion builds complete keys only. Failed observations, width
overflow and budget exhaustion keep their usual failure semantics. -/
def build (late : Later) (m : RawMolecule) (obs : CanonicalBranchNode → Option Nat) :
    Nat → CanonicalBranchNode → Option CanonicalBranchKey
  | 0,n => if m.canonicalTerminal n then m.canonicalRootKeyAuthoritativeWithRule1b? obs n true else none
  | k+1,n => do
    let root ← m.canonicalRootKeyAuthoritativeWithRule1b? obs n true
    if m.canonicalTerminal n then return root
    let cs := m.canonicalChildren n
    guard (cs.length ≤ authoritativeChildSlots)
    let ks ← cs.mapM (build late m obs k)
    return assembleCanonicalBranchKey root (ks.insertionSort (first late))

private theorem headProjection (m : RawMolecule) (obs n) :
    (m.canonicalRootKeyAuthoritativeWithRule1b? obs n true).map project =
      (label? m obs n).map singleton := by
  cases hz : m.canonicalRule1aLabelAuthoritative? n <;> cases hd : obs n <;>
    simp [canonicalRootKeyAuthoritativeWithRule1b?,label?,hz,hd]
  rfl

theorem projection (late : Later) (m : RawMolecule) (obs) (fuel : Nat) (n : CanonicalBranchNode) :
    (build late m obs fuel n).map project = RingCompleteAtomicRows.rows? m obs fuel n := by
  induction fuel generalizing n with
  | zero =>
    cases h : m.canonicalTerminal n <;> simp [build,RingCompleteAtomicRows.rows?,
      RingCompleteAtomicRows.rowsWith?,RingCompleteAtomicRows.rowsAugmented?,h,headProjection]
  | succ k ih =>
    have listEq (cs : List CanonicalBranchNode) :
        (cs.mapM (build late m obs k)).map (List.map project) = cs.mapM (RingCompleteAtomicRows.rows? m obs k) := by
      induction cs with
      | nil => rfl
      | cons c cs sub =>
        rw [List.mapM_cons,List.mapM_cons,← ih,← sub]
        cases build late m obs k c <;> cases cs.mapM (build late m obs k) <;> rfl
    have hh := headProjection m obs n
    cases term : m.canonicalTerminal n
    · unfold RingCompleteAtomicRows.rows? RingCompleteAtomicRows.rowsWith?
      rw [RingCompleteAtomicRows.rowsAugmented?]
      simp only [build,term,Bool.false_eq_true,ite_false,List.length_nil,Nat.zero_add,List.nil_append]
      by_cases width : (m.canonicalChildren n).length ≤ authoritativeChildSlots
      · simp only [width,guard,ite_true,pure_bind]
        rw [← listEq]
        cases root : m.canonicalRootKeyAuthoritativeWithRule1b? obs n true <;>
          cases z : label? m obs n <;> simp [root,z] at hh <;>
          cases kids : (m.canonicalChildren n).mapM (build late m obs k) <;>
          simp_all [stack,assemble_projection,sorted]
      · simp [guard,width]
    · simp [build,RingCompleteAtomicRows.rows?,RingCompleteAtomicRows.rowsWith?,
        RingCompleteAtomicRows.rowsAugmented?,term,headProjection]
      cases label? m obs n <;> rfl

def arm (late : Later) (m : RawMolecule) (hist : List Nat) (a : Nat) := do
  let n ← RingChemicalPriority.occurrence? m (hist ++ [a])
  build late m representedRule1bObservation (m.atomCount+1) n

private theorem armProjection (late : Later) (m hist a) :
    (arm late m hist a).map project = arm? m hist a := by
  unfold arm arm?
  cases RingChemicalPriority.occurrence? m (hist ++ [a]) <;> simp [projection]

def pair (late : Later) (m : RawMolecule) (hist : List Nat) (a b : Nat) := do
  return order late (← arm late m hist a) (← arm late m hist b)

/-- Every recursive and final lower-rule choice leaves a first unequal
atomic sphere decisive. The raw occurrence history is held fixed. -/
theorem first_decides (late : Later) {m hist a b k left}
    (hit : raw? m hist a b = some (.first k left)) :
    pair late m hist a b = some (if left then .gt else .lt) := by
  unfold raw? at hit
  rw [← armProjection late,← armProjection late] at hit
  cases x : arm late m hist a <;> cases y : arm late m hist b <;>
    simp [x,y] at hit
  rename_i l r
  have h := full (project l) (project r)
  rw [hit] at h
  cases left <;> simp_all [pair,order,Decision.sign]

structure Frame where
  p : Nat
  q : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  face : Bool

/-- Strict constitutional E/Z for a measured C=C. Root-history selection
is explicit at both ends. Ring-size naming omissions are a separate layer. -/
def frame (m : RawMolecule) (g : SpatialConfiguration) (i j : Nat) : Option Frame := do
  let p := min i j
  let q := max i j
  guard (RingAlkeneConfiguration.supportedWithIsotopes m && g.positions.length == m.atomCount &&
    m.atomZAt p == 6 && m.atomZAt q == 6 && m.bondOrder p q == 2)
  let [a,b] := (m.writtenNeighbors p).erase q | none
  let [c,d] := (m.writtenNeighbors q).erase p | none
  let face ← RingMonoalkeneReport.Exocyclic.cisArm? (fun k => g.positions[k]?) p q a b c d
  return ⟨p,q,a,b,c,d,face⟩

private def history (entered : Bool) (p q : Nat) := if entered then [q,p] else [p]

def label (cis : Bool) (x y : Ordering) : Option AlkeneEZ :=
  if x = .eq ∨ y = .eq then none else some (RingEndocyclicClosure.descriptor cis (x == .gt) (y == .gt))

/-- With strict priorities, reversing which alkene terminus starts a
single retained digraph changes E/Z exactly when only one end changes
its priority on entry. A change at both ends cancels in the descriptor. -/
theorem root_reversal_iff (face : Bool) (lf le rf re : Ordering)
    (hlf : lf ≠ .eq) (hle : le ≠ .eq) (hrf : rf ≠ .eq) (hre : re ≠ .eq) :
    label face lf re ≠ label face le rf ↔
      (lf ≠ le ∧ rf = re) ∨ (lf = le ∧ rf ≠ re) := by
  cases lf <;> cases le <;> cases rf <;> cases re <;> cases face <;> first | contradiction | decide

/-- Agreement on all four independent choices of root history tests each
endpoint separately, even when two flips cancel under root reversal. -/
theorem four_layouts_iff (face : Bool) (lf le rf re : Ordering)
    (hlf : lf ≠ .eq) (hle : le ≠ .eq) (hrf : rf ≠ .eq) (hre : re ≠ .eq) :
    (label face lf rf = label face le rf ∧ label face lf rf = label face lf re ∧
      label face lf rf = label face le re) ↔ lf = le ∧ rf = re := by
  cases lf <;> cases le <;> cases rf <;> cases re <;> cases face <;> first | contradiction | decide

abbrev Rank := List Nat → Nat → Nat → Option Ordering

def bond (rank : Rank) (f : Frame) (left right : Bool) := do
  label f.face (← rank (history left f.p f.q) f.a f.b) (← rank (history right f.q f.p) f.c f.d)

def atomic (m : RawMolecule) : Rank := fun h a b => (raw? m h a b).map Decision.sign

/-- If Rule 1a assigns E/Z, all complete recursive refinements assign
the same descriptor on this measured frame and these two histories. -/
theorem strict_bond (m : RawMolecule) (f : Frame) (left right : Bool) {z}
    (ok : bond (atomic m) f left right = some z) (late : Later) :
    bond (pair late m) f left right = some z := by
  unfold bond atomic at ok
  cases l : raw? m (history left f.p f.q) f.a f.b with
  | none => simp [l] at ok
  | some a =>
    cases r : raw? m (history right f.q f.p) f.c f.d with
    | none => simp [l,r] at ok
    | some b =>
      cases a with
      | tied => simp [l,r,label,Decision.sign] at ok
      | first k x =>
        cases b with
        | tied => simp [l,r,label,Decision.sign] at ok
        | first n y =>
          simpa only [bond,first_decides late l,first_decides late r,Option.bind_some] using
            (show label f.face (if x then .gt else .lt) (if y then .gt else .lt) = some z by
              simpa [l,r,Decision.sign] using ok)

end TetraStereo.Engine.RingAlkeneRefinement
assert_kernel_only TetraStereo.Engine.RingAlkeneRefinement.projection
assert_kernel_only TetraStereo.Engine.RingAlkeneRefinement.first_decides
assert_kernel_only TetraStereo.Engine.RingAlkeneRefinement.strict_bond
assert_kernel_only TetraStereo.Engine.RingAlkeneRefinement.root_reversal_iff
assert_kernel_only TetraStereo.Engine.RingAlkeneRefinement.four_layouts_iff
