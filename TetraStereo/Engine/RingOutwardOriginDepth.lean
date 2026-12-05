import TetraStereo.Engine.RingClosureOriginBisector
import TetraStereo.Engine.RingClosureBisector
import TetraStereo.Engine.RingMultipleBondOrigins
import TetraStereo.Engine.RingInteriorCarbonRanks

/-! On an outward component the focus and every represented duplicate origin
are prefixes of the same occurrence path. A single depth replaces a path-distance lookup. -/
namespace TetraStereo.Engine.RingOutwardOriginDepth
open OneCenter RawMolecule CanonicalComparisonFrame RingAuxiliaryClosureChoice
open RingClosureOriginBisector (represented?)
open RingDonorCentroid (Reach Cursor)
open private coordinate_prefix from TetraStereo.Engine.RingClosureBisector
open private auxiliary_distance from TetraStereo.Engine.RingClosureOriginBisector
open private source children component? cut EdgeReader from TetraStereo.Engine.RingAlkeneAuxiliary
open private follow_reach from TetraStereo.Engine.RingInteriorCarbonRanks
open private followed walk_data tree_root unpack from TetraStereo.Engine.RingRawForkExchange

/-- Distance between two sphere numbers on one path. -/
def gap (f d : Nat) := (f-d) + (d-f)

private theorem origin_prefix {v n o} (found : represented? v n = some o) :
    ∃ k, o.history.reverse = n.history.reverse.take (k+1) := by
  cases tag : n.provenance <;> simp only [represented?,tag] at found
  case ringDuplicate d => exact ⟨d,(coordinate_prefix found).1⟩
  case multipleBondDuplicate d =>
    have addr := (bond_origin_valid found).2.2
    unfold bondAddress? at addr
    obtain ⟨k,_,hk⟩ := Option.bind_eq_some_iff.mp addr
    exact ⟨k,(Option.some.inj hk).symm⟩
  all_goals contradiction

private theorem shared_append (a b : List Nat) : commonPrefixLength a (a ++ b) = a.length := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [commonPrefixLength,ih,Nat.add_comm]

private theorem along {f o p : List Nat} (hf : f <+: p) (ho : o <+: p) :
    pathDistance f o = gap f.length o.length := by
  rcases List.prefix_or_prefix_of_prefix hf ho with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · simp [pathDistance,shared_append,gap]; omega
  · rw [pathDistance_symm]
    simp [pathDistance,shared_append,gap]; omega

private theorem depth_read {v n o} (found : represented? v n = some o) {f : List Nat}
    (nonempty : f ≠ []) (outward : f <+: n.history.reverse) :
    frameDistance f.reverse o.history = gap (f.length-1) o.depth := by
  obtain ⟨k,hk⟩ := origin_prefix found
  have pre : o.history.reverse <+: n.history.reverse := hk ▸ List.take_prefix _ _
  have hf : 0 < f.length := List.length_pos_iff.mpr nonempty
  have hc := outward.length_le
  have ho : 0 < o.history.length := by
    have sz := congrArg List.length hk
    simp only [List.length_reverse,List.length_take] at sz hc
    omega
  simp only [frameDistance,List.reverse_reverse,along outward pre,List.length_reverse,
    CanonicalBranchNode.depth,gap]
  omega

/-- Apply the focus depth to cached construction distances only for duplicate
slots. Both guard failures and ordinary comparison depths are preserved. -/
def folded? (v : CanonicalSourceTree) (f : Nat) (depth : Nat) (n : CanonicalBranchNode) :=
  let old := distance? .construction v [] depth n
  if n.forcedLeaf then old.map (gap f) else old

theorem observation {v n} {f : List Nat} (nonempty : f ≠ []) (outward : f <+: n.history.reverse)
    (depth : Nat) :
    distance? .auxiliary v f.reverse depth n = folded? v (f.length-1) depth n := by
  cases tag : n.provenance with
  | realAtom | phantom => simp [folded?,distance?,tag,CanonicalBranchNode.forcedLeaf]
  | ringDuplicate d =>
    cases h : origin? v n d with
    | none => simp [folded?,distance?,tag,h,CanonicalBranchNode.forcedLeaf]
    | some o =>
      have found : represented? v n = some o := by simpa [represented?,tag] using h
      simp [folded?,distance?,tag,h,CanonicalBranchNode.forcedLeaf,depth_read found nonempty outward]
  | multipleBondDuplicate d =>
    cases h : bondOrigin? v n with
    | none => simp [folded?,distance?,tag,h,CanonicalBranchNode.forcedLeaf]
    | some o =>
      have found : represented? v n = some o := by simpa [represented?,tag] using h
      simp [folded?,distance?,tag,h,CanonicalBranchNode.forcedLeaf,depth_read found nonempty outward]

/-- For two outward duplicates of distinct construction depths, the complete
three-way comparison changes at twice the focus depth equal to their depth sum. -/
theorem threshold {v n₁ n₂ o₁ o₂} {f : List Nat} (nonempty : f ≠ [])
    (one : represented? v n₁ = some o₁) (two : represented? v n₂ = some o₂)
    (p₁ : f <+: n₁.history.reverse) (p₂ : f <+: n₂.history.reverse)
    (less : o₁.depth < o₂.depth) (s₁ s₂ : Nat) :
    (do let a ← distance? .auxiliary v f.reverse s₁ n₁
        let b ← distance? .auxiliary v f.reverse s₂ n₂
        return compareRule1bRootDistance a b) =
      some (compare (o₁.depth+o₂.depth) (2*(f.length-1))) := by
  rw [auxiliary_distance one,auxiliary_distance two,depth_read one nonempty p₁,depth_read two nonempty p₂]
  apply congrArg some
  change compare (gap _ o₂.depth) (gap _ o₁.depth) = _
  simp only [gap,Nat.compare_eq_ite_lt]
  split_ifs <;> first | rfl | omega

/-- Twice the first depth at which some pair of outward origins ceases
to have its construction order. Multiplicity at a single sphere is immaterial. -/
def firstMidpoint? (ds : List Nat) : Option Nat := do
  let a ← ds.min?
  let b ← (ds.filter (a < ·)).min?
  return a+b

/-- All strict pair priorities survive exactly until the midpoint of the two
shallowest distinct represented spheres. A one-sphere inventory works at every focus. -/
theorem all_priorities (ds : List Nat) (f : Nat) :
    (∀ x ∈ ds, ∀ y ∈ ds, x < y → gap f x < gap f y) ↔
      (firstMidpoint? ds).all (fun s => decide (2*f < s)) = true := by
  cases ha : ds.min? with
  | none =>
    obtain rfl := List.min?_eq_none_iff.mp ha
    simp [firstMidpoint?]
  | some a =>
    obtain ⟨ina,least⟩ := List.min?_eq_some_iff.mp ha
    cases hb : (ds.filter (a < ·)).min? with
    | none =>
      have cut : firstMidpoint? ds = none := by simp [firstMidpoint?,ha,hb]
      simp only [cut,Option.all_none,iff_true]
      intro x hx y hy lt
      have hax := least x hx
      have mem : y ∈ ds.filter (a < ·) := List.mem_filter.mpr ⟨hy,by simp; omega⟩
      rw [List.min?_eq_none_iff.mp hb] at mem
      contradiction
    | some b =>
      obtain ⟨inb,next⟩ := List.min?_eq_some_iff.mp hb
      obtain ⟨member,ab⟩ := List.mem_filter.mp inb
      have lt : a < b := of_decide_eq_true ab
      change _ ↔ (firstMidpoint? ds).all _ = true
      have cut : firstMidpoint? ds = some (a+b) := by simp [firstMidpoint?,ha,hb]
      rw [cut]
      simp only [Option.all_some,decide_eq_true_eq]
      constructor
      · intro ok
        have near := ok a ina b member lt
        unfold gap at near
        omega
      · intro bound x hx y hy xy
        have hax := least x hx
        have by' := next y (List.mem_filter.mpr ⟨hy,by simp; omega⟩)
        unfold gap
        omega

private theorem next_generated {m gen p t u} (tree : RingCoreCopies.occurrenceTree? m gen p = some t)
    (mem : u ∈ children t) :
    ∃ k q, q ∈ m.canonicalChildren p ∧ q.history = q.atom :: p.history ∧ RingCoreCopies.occurrenceTree? m k q = some u := by
  cases gen with
  | zero =>
    unfold RingCoreCopies.occurrenceTree? at tree
    split at tree <;> cases tree
    contradiction
  | succ k =>
    obtain ⟨cs,built,eq⟩ := Option.bind_eq_some_iff.mp tree
    cases eq
    simp only [children,unpack] at mem
    obtain ⟨q,hq,found⟩ := RingRetainedUnitPass.forOutput built mem
    exact ⟨k,q,hq,m.canonicalChildren_history _ _ hq,found⟩

/-- The entire native key on every generated outward component uses the
folded distances, including recursive sibling sorting and any fixed edge reader. -/
theorem component_exact {m gen p t} (genTree : RingCoreCopies.occurrenceTree? m gen p = some t)
    {f : List Nat} (nonempty : f ≠ []) (outward : f <+: p.history.reverse)
    (v : CanonicalSourceTree) (edge : EdgeReader) (fuel depth : Nat)
    (back : CanonicalSourceTree) (obs : Option CanonicalRule3Observation) :
    component? m (distance? .auxiliary v f.reverse) edge fuel depth back t obs =
    component? m (folded? v (f.length-1)) edge fuel depth back t obs := by
  induction fuel generalizing t gen p depth back obs with
  | zero => rfl
  | succ fuel ih =>
    unfold component?
    have localKey : m.canonicalRootKeyAuthoritativeWithRule1b? (distance? .auxiliary v f.reverse depth)
        (source t) true = m.canonicalRootKeyAuthoritativeWithRule1b? (folded? v (f.length-1) depth)
        (source t) true := by
      simp only [tree_root genTree,canonicalRootKeyAuthoritativeWithRule1b?,observation nonempty outward]
    rw [localKey]
    congr 1
    apply RingFrameTransport.mapM_congr_mem
    intro u mem
    obtain ⟨k,q,_,hq,gt⟩ := next_generated genTree mem
    have pre : f <+: q.history.reverse := by
      rw [hq,List.reverse_cons]
      exact List.prefix_append_of_prefix outward
    dsimp only
    congr 1
    funext x
    exact ih gt pre _ _ _

/-- Read only the current record. A multiple-bond copy uses its represented
atom's address in its own history, which can differ from its attachment depth. -/
def localDistance? (f depth : Nat) (n : CanonicalBranchNode) : Option Nat :=
  match n.provenance with
  | .realAtom => some depth
  | .ringDuplicate d => some (gap f d)
  | .multipleBondDuplicate _ => (bondAddress? n).map (fun p => gap f (p.length-1))
  | .phantom _ => none

private theorem extend_reach {a c : Cursor} (r : Reach a c) (hu : u ∈ children c.tree) :
    Reach a (c.enter u) := by
  induction r with
  | here => exact .step hu .here
  | step mem _ ih => exact .step mem (ih hu)

private theorem child_distance {m : RawMolecule} (admit : m.Admissible) {g root view}
    (whole : RingCoreCopies.occurrenceTree? m g (canonicalCenterRoot root) = some view)
    {c : Cursor} (reach : Reach ⟨view,none⟩ c) {u} (hu : u ∈ children c.tree)
    (record : source u ∈ m.canonicalChildren (source c.tree)) (f d : Nat) :
    folded? view f d (source u) = localDistance? f d (source u) := by
  let n := source u
  cases tag : n.provenance with
  | realAtom | phantom =>
    simp [folded?,localDistance?,distance?,CanonicalBranchNode.forcedLeaf,n] at tag ⊢; simp [tag]
  | ringDuplicate index =>
    let o := RingRawForkExchange.walk (canonicalCenterRoot root) (n.history.tail.reverse.tail.take index)
    have found : origin? view n index = some o :=
      RingOccurrenceReachability.every_closure_origin admit.1 admit.2 whole (extend_reach reach hu) tag
    obtain ⟨address,bound⟩ := coordinate_prefix found
    have sz := congrArg List.length address
    simp only [List.length_reverse,List.length_take,Nat.min_eq_left bound.le] at sz
    have dep : o.depth = index := by unfold CanonicalBranchNode.depth; omega
    change folded? view f d n = localDistance? f d n
    simp [folded?,localDistance?,distance?,CanonicalBranchNode.forcedLeaf,tag,found,dep]
  | multipleBondDuplicate k =>
    have live : (source c.tree).provenance = .realAtom := by
      cases h : (source c.tree).provenance <;> first | rfl | simp [canonicalChildren,CanonicalBranchNode.forcedLeaf,h] at record
    have route := RingOccurrenceReachability.real_occurrence_located admit.1 admit.2 whole reach live
    obtain ⟨o,found⟩ := RingMultipleBondOrigins.represented_origin_total admit whole route record
    have addr := (bond_origin_valid found).2.2
    change folded? view f d n = localDistance? f d n
    change bondOrigin? view n = some o at found
    change bondAddress? n = some o.history.reverse at addr
    simp [folded?,distance?,localDistance?,CanonicalBranchNode.forcedLeaf,tag,found,addr,CanonicalBranchNode.depth]

/-- Every outward child of a generated focus has exactly the native complete
component computation from local distances. No duplicate-origin lookup or
distance table is needed. The whole tree, its retained path and molecular
admission establish that each represented atom exists. -/
theorem outward_key {m : RawMolecule} (admit : m.Admissible) {g root view}
    (whole : RingCoreCopies.occurrenceTree? m g (canonicalCenterRoot root) = some view)
    {c : Cursor} (reach : Reach ⟨view,none⟩ c) {gen p}
    (sub : RingCoreCopies.occurrenceTree? m gen p = some c.tree) {u} (hu : u ∈ children c.tree)
    {f : List Nat} (nonempty : f ≠ []) (inside : f <+: p.history.reverse)
    (edge : EdgeReader) (fuel depth : Nat) (back : CanonicalSourceTree) (obs : Option CanonicalRule3Observation) :
    component? m (distance? .auxiliary view f.reverse) edge fuel depth back u obs =
    component? m (localDistance? (f.length-1)) edge fuel depth back u obs := by
  induction fuel generalizing c gen p u depth back obs with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨k,q,mem,hist,tree⟩ := next_generated sub hu
    have src := tree_root tree
    have record : source u ∈ m.canonicalChildren (source c.tree) := by simpa only [src,tree_root sub] using mem
    have pre : f <+: q.history.reverse := by rw [hist,List.reverse_cons]; exact List.prefix_append_of_prefix inside
    have eqn := (observation (v := view) nonempty (by simpa only [src] using pre : f <+: (source u).history.reverse) depth).trans
      (child_distance admit whole reach hu record (f.length-1) depth)
    unfold component?
    have localKey : m.canonicalRootKeyAuthoritativeWithRule1b? (distance? .auxiliary view f.reverse depth)
        (source u) true = m.canonicalRootKeyAuthoritativeWithRule1b? (localDistance? (f.length-1) depth)
        (source u) true := by simp only [canonicalRootKeyAuthoritativeWithRule1b?,eqn]
    rw [localKey]
    congr 1
    apply RingFrameTransport.mapM_congr_mem
    intro t ht
    dsimp only
    congr 1
    funext x
    exact ih (c := c.enter u) (extend_reach reach hu) tree ht pre _ _ _

/-- Directly applicable at an atom-addressed focus on the raw generated tree. -/
theorem at_path {m : RawMolecule} (admit : m.Admissible) {gen root view path c}
    (whole : RingCoreCopies.occurrenceTree? m gen (canonicalCenterRoot root) = some view)
    (located : RingTwoSidedDonors.follow? path ⟨view,none⟩ = some c)
    {u} (outward : u ∈ children c.tree) (edge : EdgeReader) (fuel depth : Nat)
    (back : CanonicalSourceTree) (obs : Option CanonicalRule3Observation) :
    component? m (distance? .auxiliary view (source c.tree).history) edge fuel depth back u obs =
    component? m (localDistance? path.length) edge fuel depth back u obs := by
  have built := (followed path gen (canonicalCenterRoot root) ⟨view,none⟩ c whole located).2
  have trace := (walk_data (canonicalCenterRoot root) path rfl rfl).1
  change (RingRawForkExchange.walk (canonicalCenterRoot root) path).history.reverse = root :: path at trace
  have hist := congrArg List.reverse ((congrArg (fun n : CanonicalBranchNode => n.history.reverse)
    (tree_root built)).trans trace)
  simp only [List.reverse_reverse] at hist
  rw [hist]
  exact outward_key admit whole (follow_reach path located) built outward (List.cons_ne_nil _ _)
    (trace ▸ List.prefix_refl _) edge fuel depth back obs

end TetraStereo.Engine.RingOutwardOriginDepth
assert_kernel_only TetraStereo.Engine.RingOutwardOriginDepth.observation
assert_kernel_only TetraStereo.Engine.RingOutwardOriginDepth.threshold
assert_kernel_only TetraStereo.Engine.RingOutwardOriginDepth.component_exact
assert_kernel_only TetraStereo.Engine.RingOutwardOriginDepth.outward_key
assert_kernel_only TetraStereo.Engine.RingOutwardOriginDepth.at_path
assert_kernel_only TetraStereo.Engine.RingOutwardOriginDepth.all_priorities
