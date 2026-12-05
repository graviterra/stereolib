import TetraStereo.Engine.RingOccurrenceReachability

/-! On a fixed occurrence tree compare the distance observation at a ring
duplicate with that at a real node in the same comparison sphere. -/
namespace TetraStereo.Engine.RingClosureBisector
open OneCenter RawMolecule CanonicalComparisonFrame RingAuxiliaryClosureChoice RingDonorCentroid
open private walk_data from TetraStereo.Engine.RingRawForkExchange
open private RingAlkeneAuxiliary.source from TetraStereo.Engine.RingAlkeneAuxiliary

private theorem common_bounds (x y : List Nat) :
    commonPrefixLength x y ≤ x.length ∧ commonPrefixLength x y ≤ y.length := by
  induction x generalizing y with
  | nil => simp [commonPrefixLength]
  | cons a xs ih =>
    cases y with
    | nil => simp [commonPrefixLength]
    | cons b ys =>
      obtain ⟨hx,hy⟩ := ih ys
      by_cases h : a = b <;> simp [commonPrefixLength,h]; omega

private theorem common_take (x y : List Nat) (k : Nat) :
    commonPrefixLength x (y.take k) = min (commonPrefixLength x y) k := by
  induction x generalizing y k with
  | nil => simp [commonPrefixLength]
  | cons a xs ih =>
    cases y with
    | nil => simp [commonPrefixLength]
    | cons b ys =>
      cases k with
      | zero => simp [commonPrefixLength]
      | succ k =>
        by_cases h : a = b <;> simp [commonPrefixLength,h,ih]; omega

/-- The shared steps beyond the ancestor determine the sign. Branches off the
closure path contribute the same distance to both ends and cancel. -/
theorem prefix_bisector (focus path : List Nat) (k : Nat) (bound : k ≤ path.length) :
    compareRule1bRootDistance (pathDistance focus (path.take k)) (pathDistance focus path) =
      compare (path.length-k) (2*(commonPrefixLength focus path-k)) := by
  have ⟨x,y⟩ := common_bounds focus path
  simp only [compareRule1bRootDistance,flip,pathDistance,List.length_take,
    Nat.min_eq_left bound,common_take]
  simp only [Nat.compare_eq_ite_lt]
  split_ifs <;> first | rfl | omega

/-- The actual distance-reader comparison before the guarded rank table
decides whether the two kinds of slot can be compared. -/
def sameSphereOrder? (metric : Metric) (view : CanonicalSourceTree) (focus : List Nat)
    (depth : Nat) (duplicate real : CanonicalBranchNode) : Option Ordering := do
  let left ← distance? metric view focus depth duplicate
  let right ← distance? metric view focus depth real
  return compareRule1bRootDistance left right

private theorem coordinate_prefix {view n d o} (found : origin? view n d = some o) :
    o.history.reverse = n.history.reverse.take (d+1) ∧ d+1 < n.history.length := by
  have address := (origin_valid found).2.2
  unfold origin? at found
  obtain ⟨_,gate,_⟩ := Option.bind_eq_some_iff.mp found
  have bound : d < n.history.tail.length := by
    by_contra h
    simp only [guard,h,ite_false] at gate
    contradiction
  cases hist : n.history with
  | nil => simp [hist] at bound
  | cons a rest =>
    simp only [hist,List.tail_cons] at bound
    constructor
    · simpa [duplicateRootwardCoordinate,hist,
        List.take_append_of_le_length (by simpa using bound : d+1 ≤ rest.reverse.length)] using address
    · simpa [hist] using bound

/-- At every generated ring duplicate, measuring from an arbitrary comparison
focus gives the midpoint test on the ancestor-to-duplicate segment. A real
competitor contributes the common comparison sphere's depth. -/
theorem generated_mixed_order {m : RawMolecule} (admit : m.Admissible) {gen root view}
    (tree : RingCoreCopies.occurrenceTree? m gen (canonicalCenterRoot root) = some view)
    {c : Cursor} (route : Reach ⟨view,none⟩ c) {d : Nat}
    (tag : (RingAlkeneAuxiliary.source c.tree).provenance = .ringDuplicate d)
    (focus : List Nat) (real : CanonicalBranchNode) (live : real.provenance = .realAtom) :
    let n := RingAlkeneAuxiliary.source c.tree
    let path := n.history.reverse
    sameSphereOrder? .auxiliary view focus (frameDistance focus n.history) n real =
      some (compare (path.length-(d+1)) (2*(commonPrefixLength focus.reverse path-(d+1)))) := by
  have found := RingOccurrenceReachability.every_closure_origin admit.1 admit.2 tree route tag
  obtain ⟨address,bound⟩ := coordinate_prefix found
  have dist := (distance_pair tag found focus (frameDistance focus (RingAlkeneAuxiliary.source c.tree).history)).2
  apply Option.bind_eq_some_iff.mpr
  refine ⟨_,dist,Option.bind_eq_some_iff.mpr ⟨frameDistance focus (RingAlkeneAuxiliary.source c.tree).history,
    by simp [distance?,live],?_⟩⟩
  change some (compareRule1bRootDistance _ _) = _
  simp only [frameDistance,address]
  apply congrArg some
  apply prefix_bisector
  simpa using bound.le

/-- At the original chemical root, both implemented distances put a generated
ring duplicate ahead of a real node in its construction sphere. -/
theorem construction_sphere {m : RawMolecule} (admit : m.Admissible) {gen root view}
    (tree : RingCoreCopies.occurrenceTree? m gen (canonicalCenterRoot root) = some view)
    {c : Cursor} (route : Reach ⟨view,none⟩ c) {d : Nat}
    (tag : (RingAlkeneAuxiliary.source c.tree).provenance = .ringDuplicate d)
    (real : CanonicalBranchNode) (live : real.provenance = .realAtom) (metric : Metric) :
    let n := RingAlkeneAuxiliary.source c.tree
    sameSphereOrder? metric view [root] n.depth n real = some .gt := by
  let n := RingAlkeneAuxiliary.source c.tree
  let path := n.history.tail.reverse.tail.take d
  let o := RingRawForkExchange.walk (canonicalCenterRoot root) path
  have found : origin? view n d = some o :=
    RingOccurrenceReachability.every_closure_origin admit.1 admit.2 tree route tag
  obtain ⟨address,bound⟩ := coordinate_prefix found
  have len := congrArg List.length address
  have fit : d+1 ≤ n.history.length := bound.le
  simp only [List.length_reverse,List.length_take,Nat.min_eq_left fit] at len
  have trace := (walk_data (canonicalCenterRoot root) path rfl rfl).1
  change o.history.reverse = [root] ++ path at trace
  have aux : frameDistance [root] o.history = o.depth := by
    have olen := congrArg List.length trace
    simp at olen
    simp [frameDistance,pathDistance,trace,commonPrefixLength,CanonicalBranchNode.depth,olen]
    omega
  have pair := distance_pair tag found [root] n.depth
  have reading : distance? metric view [root] n.depth n = some o.depth := by
    cases metric with
    | construction => exact pair.1
    | auxiliary => simpa only [aux] using pair.2
  change sameSphereOrder? metric view [root] n.depth n real = some .gt
  have prior : o.depth < n.depth := by unfold CanonicalBranchNode.depth; omega
  have other : distance? metric view [root] n.depth real = some n.depth := by simp [distance?,live]
  unfold sameSphereOrder?
  rw [reading,other]
  simp [compareRule1bRootDistance,flip,Nat.compare_eq_ite_lt,prior, Nat.not_lt.mpr prior.le]

private theorem skip_prefix {α : Type} (cmp : α → α → Ordering)
    (refl : ∀ x, cmp x x = .eq) (pre left right : List α) :
    List.compareLex cmp (pre ++ left) (pre ++ right) = List.compareLex cmp left right := by
  induction pre with
  | nil => rfl
  | cons x xs ih => simp [List.compareLex,refl,ih]

private theorem self_list {α : Type} (cmp : α → α → Ordering) (refl : ∀ x, cmp x x = .eq) (xs : List α) :
    List.compareLex cmp xs xs = .eq := by simpa using skip_prefix cmp refl xs [] []

/-- Lift the midpoint rule to arbitrary complete Rule 1b tables with one
differing position. Earlier spheres and sibling addresses can be arbitrarily
long. At the midpoint the whole layer comparison ties. -/
theorem single_mixed_slot (focus path : List Nat) (k : Nat) (bound : k ≤ path.length)
    (before after : List (List CanonicalNatEntry)) (earlier later : List CanonicalNatEntry) (slot : List Nat) :
    let layers := fun d => before ++ (earlier ++ (slot,d) :: later) :: after
    compareSparseCanonicalLayers compareRule1bRootDistance
      (layers (pathDistance focus (path.take k))) (layers (pathDistance focus path)) =
      compare (path.length-k) (2*(commonPrefixLength focus path-k)) := by
  have entrySelf (x : CanonicalNatEntry) : compareSparseCanonicalEntry compareRule1bRootDistance x x = .eq := by
    obtain ⟨a,v⟩ := x
    rw [compareSparseCanonicalEntry_samePath]
    simp [compareRule1bRootDistance,flip]
  have rowSelf (xs : List CanonicalNatEntry) : compareSparseCanonicalLayer compareRule1bRootDistance xs xs = .eq :=
    self_list _ entrySelf xs
  dsimp only
  unfold compareSparseCanonicalLayers
  rw [skip_prefix _ rowSelf]
  simp only [List.compareLex]
  unfold compareSparseCanonicalLayer
  rw [skip_prefix _ entrySelf]
  simp only [List.compareLex,compareSparseCanonicalEntry_samePath,prefix_bisector _ _ _ bound]
  have tailEq := self_list _ entrySelf later
  have restEq : List.compareLex (List.compareLex (compareSparseCanonicalEntry compareRule1bRootDistance))
      after after = .eq := self_list _ rowSelf after
  cases compare (path.length-k) (2*(commonPrefixLength focus path-k)) <;> simp [tailEq,restEq]

private theorem common_append (xs tail : List Nat) :
    commonPrefixLength xs (xs ++ tail) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [commonPrefixLength,ih,Nat.add_comm]

/-- Along the closure path, a focus a steps after the represented occurrence
and b steps before the duplicate compares the two positions by b versus a. -/
theorem along_closure (origin towardFocus towardLeaf : List Nat) :
    let focus := origin ++ towardFocus
    let leaf := focus ++ towardLeaf
    compareRule1bRootDistance (pathDistance focus origin) (pathDistance focus leaf) =
      compare towardLeaf.length towardFocus.length := by
  dsimp only
  have before : commonPrefixLength (origin ++ towardFocus) origin = origin.length := by
    induction origin with
    | nil => cases towardFocus <;> rfl
    | cons x xs ih => simp [commonPrefixLength,ih,Nat.add_comm]
  simp only [pathDistance,before,common_append,List.length_append,compareRule1bRootDistance,flip]
  congr 1 <;> omega

end TetraStereo.Engine.RingClosureBisector
assert_kernel_only TetraStereo.Engine.RingClosureBisector.prefix_bisector
assert_kernel_only TetraStereo.Engine.RingClosureBisector.generated_mixed_order
assert_kernel_only TetraStereo.Engine.RingClosureBisector.single_mixed_slot
assert_kernel_only TetraStereo.Engine.RingClosureBisector.along_closure
assert_kernel_only TetraStereo.Engine.RingClosureBisector.construction_sphere
