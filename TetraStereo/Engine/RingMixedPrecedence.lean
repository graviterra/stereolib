import TetraStereo.Engine.RingAuxiliaryClosureChoice

/-! Certify a ranked comparison under all placements of real nodes among
duplicate distances. Same-kind comparisons retain the supplied distance order. -/
namespace TetraStereo.Engine.RingMixedPrecedence
open OneCenter RawMolecule

abbrev Policy := Nat → Nat → Ordering
abbrev Slot := Bool × Nat
abbrev Layers := List (List (List Nat × Slot))

def copyFirst : Policy := fun _ _ => .gt
def realFirst : Policy := fun _ _ => .lt
def numeric : Policy := compareRule1bRootDistance

def slot (p : Policy) (a b : Slot) : Ordering :=
  if a.1 = b.1 then compareRule1bRootDistance a.2 b.2
  else if a.1 then p a.2 b.2 else (p b.2 a.2).swap

/-- Lexicographic composition cannot hide the first mixed slot at which
the two extremal policies disagree. -/
private def Span (a b v : Ordering) := (a = b ∧ v = a) ∨ (a = .lt ∧ b = .gt) ∨ (a = .gt ∧ b = .lt)

private theorem fixed (o : Ordering) : Span o o o := Or.inl ⟨rfl,rfl⟩

private theorem join {a b v c d w : Ordering} (h : Span a b v) (t : Span c d w) :
    Span (a.then c) (b.then d) (v.then w) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases v <;> first | exact t | exact fixed _
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)

private theorem liftList {α : Type} {x y z : α → α → Ordering}
    (law : ∀ a b, Span (x a b) (y a b) (z a b)) (as bs : List α) :
    Span (as.compareLex x bs) (as.compareLex y bs) (as.compareLex z bs) := by
  induction as generalizing bs with
  | nil => cases bs <;> exact fixed _
  | cons a as ih =>
    cases bs with
    | nil => exact fixed _
    | cons b bs => simp only [List.compareLex_cons_cons]; exact join (law a b) (ih bs)

private theorem spans (p : Policy) (x y : Layers) :
    Span (compareSparseCanonicalLayers (slot copyFirst) x y)
      (compareSparseCanonicalLayers (slot realFirst) x y) (compareSparseCanonicalLayers (slot p) x y) := by
  apply liftList
  intro a b
  apply liftList
  rintro ⟨addr,tag,d⟩ ⟨other,kind,e⟩
  apply join (fixed _)
  cases tag <;> cases kind <;> simp [slot,copyFirst,realFirst,Span,Ordering.byKey]

private def erase (x : Layers) : List (List CanonicalNatEntry) :=
  x.map fun row => row.map fun e => (e.1,e.2.2)

private theorem listMap {α β : Type} {g : α → β} {c : α → α → Ordering} {k : β → β → Ordering}
    (h : ∀ a b, c a b = k (g a) (g b)) (xs ys : List α) :
    xs.compareLex c ys = (xs.map g).compareLex k (ys.map g) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys => simp [List.compareLex_cons_cons,h,ih]

private theorem erased (x y : Layers) : compareSparseCanonicalLayers (slot numeric) x y =
    compareSparseCanonicalLayers compareRule1bRootDistance (erase x) (erase y) := by
  apply listMap
  intro a b
  apply listMap
  rintro ⟨u,t,d⟩ ⟨v,s,e⟩
  have same : slot numeric (t,d) (s,e) = compareRule1bRootDistance d e := by
    cases t <;> cases s <;> simp [slot,numeric,compareRule1bRootDistance,flip]
    exact (Std.OrientedCmp.eq_swap ..).symm
  simp only [compareSparseCanonicalEntry,compareLex,Ordering.byKey,same]

/-- Cross-check both projections of the zipped table, including all sparse
addresses. A missing row, missing slot or mismatched address fails admission. -/
def attach? (k : CanonicalBranchKey) : Option Layers := do
  let tags := k.sourceNodes.map fun row => row.map fun (a,n) => (a,n.forcedLeaf)
  let x := k.rule1b.zipWith (fun row flags =>
    row.zipWith (fun (a,d) (_,t) => (a,(t,d))) flags) tags
  if erase x == k.rule1b && (x.map fun row => row.map fun e => (e.1,e.2.1)) == tags then some x else none

private theorem attached {k : CanonicalBranchKey} {x} (ok : attach? k = some x) :
    erase x = k.rule1b := by
  simp only [attach?] at ok
  split at ok <;> simp_all

def ordering (p : Policy) (a b : CanonicalBranchKey) (x y : Layers) : Ordering :=
  (compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a).then
    ((compareSparseCanonicalLayers (slot p) x y).then (compareSparseCanonicalLayers compare a.rule2 b.rule2))

private theorem orders (p : Policy) (a b : CanonicalBranchKey) (x y : Layers) :
    Span (ordering copyFirst a b x y) (ordering realFirst a b x y) (ordering p a b x y) :=
  join (fixed _) (join (spans p x y) (fixed _))

/-- Report agreement only when both opposite mixed precedences agree. -/
def consensus (a b : CanonicalBranchKey) (x y : Layers) : Option Ordering :=
  let hi := ordering copyFirst a b x y
  if hi = ordering realFirst a b x y then some hi else none

theorem consensus_iff (a b : CanonicalBranchKey) (x y : Layers) (o : Ordering) :
    consensus a b x y = some o ↔ ∀ p, ordering p a b x y = o := by
  simp only [consensus]
  constructor
  · intro hit p
    split at hit
    · rename_i eqn
      obtain ⟨_,h⟩ | ⟨l,r⟩ | ⟨l,r⟩ := orders p a b x y <;> simp_all
    · contradiction
  · intro h
    simp [h]

/-- Refusal has two explicit strict opposite witnesses on these layouts. -/
theorem opposite {a b : CanonicalBranchKey} {x y} (bad : consensus a b x y = none) :
    (ordering copyFirst a b x y = .lt ∧ ordering realFirst a b x y = .gt) ∨
    (ordering copyFirst a b x y = .gt ∧ ordering realFirst a b x y = .lt) := by
  rcases orders numeric a b x y with ⟨eqn,_⟩ | h
  · simp [consensus,eqn] at bad
  · exact h

private theorem native {a b : CanonicalBranchKey} {x y} (l : attach? a = some x) (r : attach? b = some y) :
    ordering numeric a b x y = compareCanonicalBranchKeys a b := by
  simp only [ordering,erased,attached l,attached r,compareCanonicalBranchKeys,compareLex,Ordering.byKey]

/-- Respect the production guard against falling through an incomplete
Rule 1a tie. A strict Rule 1a comparison needs no copy-status lookup. -/
def compare? (a b : CanonicalBranchKey) : Option Ordering := do
  let atomic := compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a
  if atomic != .eq then return atomic
  guard (a.complete && b.complete)
  consensus a b (← attach? a) (← attach? b)

theorem compatible {a b : CanonicalBranchKey} {o} (ok : compare? a b = some o) :
    compareCanonicalBranchKeys? a b = some o := by
  unfold compare? at ok
  cases h : compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a with
  | lt | gt => simpa [compareCanonicalBranchKeys?,h] using ok
  | eq =>
    cases fin : a.complete && b.complete
    · simp [h,fin] at ok
    · simp only [h,fin,guard,ite_true,
        pure_bind,Option.bind_eq_bind] at ok
      obtain ⟨x,l,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨y,r,cert⟩ := Option.bind_eq_some_iff.mp more
      simpa [compareCanonicalBranchKeys?,h,fin,← native l r] using
        congrArg some ((consensus_iff _ _ _ _ _).mp cert numeric)

private def tags (x : Layers) := x.map fun row => row.map fun e => (e.1,e.2.1)

private theorem lex_same {α β : Type} (mark : α → β) {p q : α → α → Ordering}
    (same : ∀ a b, mark a = mark b → p a b = q a b)
    (as bs : List α) (matched : as.map mark = bs.map mark) :
    as.compareLex p bs = as.compareLex q bs := by
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      obtain ⟨head,tail⟩ := List.cons.inj matched
      simp only [List.compareLex_cons_cons,same a b head,ih bs tail]

private theorem same_policy (p q : Policy) (x y : Layers) (same : tags x = tags y) :
    compareSparseCanonicalLayers (slot p) x y = compareSparseCanonicalLayers (slot q) x y := by
  apply lex_same _ _ x y same
  intro u v row
  apply lex_same _ _ u v row
  rintro ⟨a,i,d⟩ ⟨b,j,e⟩ h
  have t : (a,i) = (b,j) := h
  cases t
  simp [compareSparseCanonicalEntry,compareLex,Ordering.byKey,slot]

open private duplicateSlots from TetraStereo.Engine.RingAuxiliaryClosureChoice

private theorem attached_tags {k : CanonicalBranchKey} {x} (ok : attach? k = some x) :
    tags x = duplicateSlots k := by
  simp only [attach?] at ok
  split at ok
  · rename_i check
    cases ok
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp check).2
  · contradiction

/-- On complete, aligned tables, every Rule 1a tie accepted by the original
identical-slot guard is accepted with exactly the native answer. -/
theorem matching_slots {a b : CanonicalBranchKey} {x y : Layers}
    (left : attach? a = some x) (right : attach? b = some y)
    (complete : (a.complete && b.complete) = true) (same : duplicateSlots a = duplicateSlots b) :
    compare? a b = compareCanonicalBranchKeys? a b := by
  have equal := (attached_tags left).trans (same.trans (attached_tags right).symm)
  have result := (consensus_iff a b x y (compareCanonicalBranchKeys a b)).mpr (by
    intro p
    rw [← native left right]
    unfold ordering
    rw [same_policy p numeric x y equal])
  cases h : compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a <;>
    simp [compare?,compareCanonicalBranchKeys?,h,complete,left,right,result]

/-- Treating every unspecified real/copy comparison as equality is
incompatible with a transitive comparator once two copy depths occur. -/
theorem unique_tied_depth (p : Policy) [Std.TransCmp (slot p)] (d e s : Nat)
    (h : p d s = .eq) (k : p e s = .eq) : d = e := by
  have left : slot p (true,d) (false,s) = .eq := by simp [slot,h]
  have right : slot p (false,s) (true,e) = .eq := by simp [slot,k]
  have tie := Std.TransCmp.eq_trans left right
  change compare e d = .eq at tie
  exact (compare_eq_iff_eq.mp tie).symm

end TetraStereo.Engine.RingMixedPrecedence
assert_kernel_only TetraStereo.Engine.RingMixedPrecedence.consensus_iff
assert_kernel_only TetraStereo.Engine.RingMixedPrecedence.opposite
assert_kernel_only TetraStereo.Engine.RingMixedPrecedence.compatible
assert_kernel_only TetraStereo.Engine.RingMixedPrecedence.matching_slots
assert_kernel_only TetraStereo.Engine.RingMixedPrecedence.unique_tied_depth
