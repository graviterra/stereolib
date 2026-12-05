import TetraStereo.Engine.RingRecursiveDonors

/-! The number of consecutive stereo-profile requests is bounded by the
sizes of the actual tetrahedral cuts. Path lengths between donors are free. -/
namespace TetraStereo.Engine.RingDonorDepth
open OneCenter RawMolecule RingDonorCentroid RingAuxiliaryClosureChoice RingRecursiveDonors
open RingCoreDirection (nodes)
open private RingAlkeneAuxiliary.children RingAlkeneAuxiliary.source RingAlkeneAuxiliary.cut
  from TetraStereo.Engine.RingAlkeneAuxiliary
open private needsProfile from TetraStereo.Engine.RingTwoSidedDonors
open private toList_mass from TetraStereo.Engine.RingCoreDirection
open private child_lt small_below oriented_children from TetraStereo.Engine.RingDonorCentroid

private abbrev kids := RingAlkeneAuxiliary.children

/-- A slot selected for a stereo profile by the production comparator.
Each query records its own closure metric and path. -/
def Requested (m : RawMolecule) (root : Nat) (view : CanonicalSourceTree) (c : Cursor)
    (side : CanonicalSourceTree) : Prop :=
  ∃ path metric ks rs i, keysAt? m root path metric view c = some ks ∧
    ranks? ks = some rs ∧ needsProfile rs i = true ∧ c.sides[i]? = some side

private theorem four_sides {m root path metric view c ks}
    (read : keysAt? m root path metric view c = some ks) : c.sides.length = 4 := by
  unfold keysAt? at read
  obtain ⟨_,h,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,p,_⟩ := Option.bind_eq_some_iff.mp read
  simp [guard] at h p
  have len := p.2.length_eq
  simpa [h.2.1] using len

private theorem partner {m root view c s} (q : Requested m root view c s) :
    c.sides.length = 4 ∧ s ∈ c.sides ∧
      ∃ t ∈ c.sides, t ≠ s ∧ nodes t = nodes s := by
  obtain ⟨_,_,_,_,_,keys,rank,need,slot⟩ := q
  obtain ⟨_,a,b,found,other,diff,mass⟩ := RingDonorDemand.requested_partner keys rank need
  obtain rfl := Option.some.inj (slot.symm.trans found)
  exact ⟨four_sides keys,List.mem_of_getElem? slot,b,List.mem_of_getElem? other,
    by rintro rfl; exact diff rfl,mass.symm⟩

private theorem positive (s : CanonicalSourceTree) : 0 < nodes s := by
  cases s
  simp [nodes]

private theorem count_le (xs : List CanonicalSourceTree) : xs.length ≤ (xs.map nodes).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have := positive x
    omega

private theorem two_sides {xs : List CanonicalSourceTree} {s t} (hs : s ∈ xs)
    (ht : t ∈ xs) (different : t ≠ s) (same : nodes t = nodes s) :
    2 * nodes s + xs.length ≤ (xs.map nodes).sum + 2 := by
  have other := (List.mem_erase_of_ne different).mpr ht
  have one := List.perm_cons_erase hs
  have two := List.perm_cons_erase other
  have m1 := (one.map nodes).sum_eq
  have m2 := (two.map nodes).sum_eq
  have l1 := one.length_eq
  have l2 := two.length_eq
  have rest := count_le ((xs.erase s).erase t)
  simp only [List.length_cons,List.map_cons,List.sum_cons] at *
  omega

private theorem sizes (c : Cursor) : c.total = 1 + (c.sides.map nodes).sum ∧
    nodes c.tree = 1 + ((kids c.tree).map nodes).sum := by
  obtain ⟨⟨n,cs⟩,back⟩ := c
  simp [Cursor.total,Cursor.sides,kids,RingAlkeneAuxiliary.children,nodes,toList_mass]
  omega

/-- The queried carbon and its two other incidences occupy at least three
occurrences outside a demanded side and its equally large partner. -/
theorem first_bound {m root view c s} (q : Requested m root view c s) :
    2 * nodes s + 3 ≤ c.total := by
  obtain ⟨four,hs,t,ht,diff,same⟩ := partner q
  have mass := two_sides hs ht diff same
  have sz := (sizes c).1
  omega

private theorem walk_size {c d : Cursor} (h : Reach c d) : nodes d.tree ≤ nodes c.tree := by
  induction h with
  | here => exact le_rfl
  | step mem _ ih => exact ih.trans (child_lt _ mem).le

/-- At a deeper donor, its incoming side is strictly larger than each
child. The tied children leave room for the donor and a third child. -/
theorem donor_bound {m root view c s dst u} (q : Requested m root view c s)
    (walk : Reach (enterSide c s) dst) (next : Requested m root view dst u) :
    2 * nodes u + 2 ≤ nodes dst.tree := by
  obtain ⟨_,_,t,ht,ne,same⟩ := partner q
  let back := RingAlkeneAuxiliary.cut c.oriented s none
  have rem : t ∈ (kids c.oriented).erase s := by
    rw [show kids c.oriented = c.sides from oriented_children c]
    exact (List.mem_erase_of_ne ne).mpr ht
  have hback : t ∈ kids back := by
    simpa [back,kids,RingAlkeneAuxiliary.cut,RingAlkeneAuxiliary.children] using rem
  have small : nodes s ≤ nodes back := same ▸ (child_lt (⟨back,none⟩ : Cursor) hback).le
  obtain ⟨b,hb,big⟩ := small_below walk rfl small
  obtain ⟨four,hu,v,hv,diff,eqn⟩ := partner next
  simp [Cursor.sides,hb] at four hu hv
  have pair : u ∈ kids dst.tree ∧ v ∈ kids dst.tree := by
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact False.elim (diff rfl)
    · have := child_lt dst hv; omega
    · have := child_lt dst hu; omega
    · exact ⟨hu,hv⟩
  have mass := two_sides pair.1 pair.2 diff eqn
  have sz := (sizes dst).2
  have arity : (kids dst.tree).length + 1 = 4 := by
    simpa only [Cursor.sides,hb,Option.toList_some,List.cons_append,List.nil_append,List.length_cons] using (partner next).1
  omega

theorem next_bound {m root view c s dst u} (q : Requested m root view c s)
    (walk : Reach (enterSide c s) dst) (next : Requested m root view dst u) :
    2 * nodes u + 2 ≤ nodes s :=
  (donor_bound q walk next).trans (walk_size walk)

/-- Saturating the one-step bound forces the next donor to be precisely
the entry occurrence. Every intervening edge would cost another occurrence. -/
theorem no_spacer_of_equality {m root view c s dst u} (q : Requested m root view c s)
    (walk : Reach (enterSide c s) dst) (next : Requested m root view dst u)
    (tight : 2 * nodes u + 2 = nodes s) : dst = enterSide c s := by
  have bound := donor_bound q walk next
  cases walk with
  | here => rfl
  | step mem rest =>
    have lt := child_lt _ mem
    have le := walk_size rest
    change nodes _ < nodes s at lt
    simp only [Cursor.enter] at le
    omega

/-- Start with an actual requested ligand. Each step follows any number
of occurrence-tree edges inside it and enters a further requested ligand. -/
inductive Chain (m : RawMolecule) (root : Nat) (view : CanonicalSourceTree) :
    Cursor → CanonicalSourceTree → Nat → CanonicalSourceTree → Prop where
  | last (first : Requested m root view c s) : Chain m root view c s 0 s
  | next (first : Requested m root view c s) (walk : Reach (enterSide c s) d)
      (rest : Chain m root view d t k leaf) : Chain m root view c s (k+1) leaf

theorem Chain.first (h : Chain m root view c s k leaf) : Requested m root view c s := by
  cases h <;> assumption

theorem Chain.inside (h : Chain m root view c s k leaf) :
    2 ^ k * (nodes leaf + 2) ≤ nodes s + 2 := by
  induction h with
  | last => simp
  | next q walk rest ih =>
    have step := next_bound q walk rest.first
    rw [pow_succ]
    nlinarith

/-- For d actual requests on a single dependency path, at least
2^d times (the final component size plus two), less one, is present
in the original tree. Every intermediate comparison may choose its own
closure metric. -/
theorem Chain.budget (h : Chain m root view c s k leaf) :
    2 ^ (k+1) * (nodes leaf + 2) ≤ c.total + 1 := by
  have first := first_bound h.first
  have inside := h.inside
  rw [pow_succ]
  nlinarith

theorem Chain.depth (h : Chain m root view c s k leaf) :
    k+1 ≤ ((c.total+1) / (nodes leaf+2)).log2 := by
  have le := (Nat.le_div_iff_mul_le (by omega : 0 < nodes leaf + 2)).mpr h.budget
  apply (Nat.le_log2 ?_).mpr le
  have := Nat.two_pow_pos (k+1)
  omega

open private forward_cursor from TetraStereo.Engine.RingDonorDemand
open private strictFrame? from TetraStereo.Engine.RingAuxiliaryClosureChoice
open private RingAlkeneAuxiliary.coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary

/-- Select the unique real incidence for the named atom if its actual
rank-table slot requests a stereo profile. -/
def select? (m : RawMolecule) (root : Nat) (view : CanonicalSourceTree)
    (c : Cursor) (metric : Metric) (atom : Nat) : Option CanonicalSourceTree := do
  let path := (RingAlkeneAuxiliary.source c.tree).history.reverse.tail
  let ks ← keysAt? m root path metric view c
  let rs ← ranks? ks
  let [(side,_)] := c.sides.zipIdx.filter (fun (s,i) =>
    !(RingAlkeneAuxiliary.source s).forcedLeaf && (RingAlkeneAuxiliary.source s).atom == atom && needsProfile rs i) | none
  return side

theorem select_requested {m root view c metric atom side}
    (hit : select? m root view c metric atom = some side) : Requested m root view c side := by
  unfold select? at hit
  obtain ⟨ks,keys,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨rs,rank,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  rename_i s i found
  cases hit
  have mem := List.mem_filter.mp (found ▸ List.mem_cons_self :
    (side,i) ∈ c.sides.zipIdx.filter (fun (s,i) =>
      !(RingAlkeneAuxiliary.source s).forcedLeaf && (RingAlkeneAuxiliary.source s).atom == atom && needsProfile rs i))
  exact ⟨_,_,_,_,i,keys,rank,(Bool.and_eq_true_iff.mp mem.2).2,List.mk_mem_zipIdx_iff_getElem?.mp mem.1⟩

/-- From a requested ligand, walk along zero or more real incidences to
the next donor, then name the ligand requested there. -/
structure Step where
  walk : List Nat
  atom : Nat
  deriving Repr

/-- Follow the nested requests of the recursive donor reader. A nested
site must reach its dependent comparison after the strict-frame check. -/
def lastSide? (m : RawMolecule) (root : Nat) (metric : Metric) (mode : RootHand)
    (view : CanonicalSourceTree) : Cursor → Nat → List Step → Option CanonicalSourceTree
  | c,atom,[] => select? m root view c metric atom
  | c,atom,step::rest => do
    let s ← select? m root view c metric atom
    let d ← RingTwoSidedDonors.follow? step.walk (enterSide c s)
    guard (strictFrame? m view root mode (RingAlkeneAuxiliary.source d.tree)).isNone
    lastSide? m root metric mode view d step.atom rest

theorem lastSide_chain {m root metric mode view c atom rest leaf}
    (hit : lastSide? m root metric mode view c atom rest = some leaf) :
    ∃ s, Chain m root view c s rest.length leaf := by
  induction rest generalizing c atom with
  | nil => exact ⟨_,.last (select_requested hit)⟩
  | cons step rest ih =>
    unfold lastSide? at hit
    obtain ⟨s,q,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨d,walk,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,tail⟩ := ih hit
    exact ⟨s,.next (select_requested q) (forward_cursor walk) tail⟩

/-- Return the original occurrence-tree size and the final requested
component size for a certified chain, starting at any real focus. -/
def counts? (m : RawMolecule) (root : Nat) (focus : List Nat) (metric : Metric) (mode : RootHand)
    (atom : Nat) (rest : List Step) : Option (Nat × Nat) := do
  guard (RingAlkeneConfiguration.supported m && m.bonds.all (·.kind == ParsedBondKind.single))
  let view ← RingAlkeneAuxiliary.coreTree? m root []
  let c ← RingTwoSidedDonors.follow? focus ⟨view,none⟩
  let leaf ← lastSide? m root metric mode view c atom rest
  return (nodes view,nodes leaf)

theorem counts_bound {m root focus metric mode atom rest total finalSize}
    (hit : counts? m root focus metric mode atom rest = some (total,finalSize)) :
    2 ^ (rest.length+1) * (finalSize+2) ≤ total+1 := by
  unfold counts? at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨view,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨c,walk,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨leaf,trace,eqn⟩ := Option.bind_eq_some_iff.mp hit
  cases eqn
  obtain ⟨_,chain⟩ := lastSide_chain trace
  have sz := (forward_cursor walk).total_eq
  have bound := chain.budget
  rw [← sz] at bound
  simpa [Cursor.total] using bound

section Propagation
open RingAlkeneDonors RingRetainedStereoDecision
open private Site.labels? rayOrder? from TetraStereo.Engine.RingAlkeneDonors
open private RingDonorTraversal.cmp RingDonorTraversal.rank rayOrder_decompose
  from TetraStereo.Engine.RingDonorTraversal

/-- A difference in stereogenic-unit class at the very first occurrence
decides Rule 4a independently of every descendant and every sibling rank. -/
theorem leading_unit {x y : ArmProfile} (h : x.unit.value ≠ y.unit.value) (rev : Bool) :
    decide? x y rev = some ⟨some .unit,if x.unit.value > y.unit.value then 1 else -1⟩ := by
  rcases lt_or_gt_of_ne h with lt | gt
  · have cmp : compare x.unit.value y.unit.value = .lt := compare_lt_iff_lt.mpr lt
    simp [decide?,RingRetainedUnitPass.signed,RingStereoSiblingPass.Branch.word,
      List.compare_cons_cons,cmp,show ¬x.unit.value > y.unit.value by omega]
  · have cmp : compare x.unit.value y.unit.value = .gt := compare_gt_iff_gt.mpr gt
    simp [decide?,RingRetainedUnitPass.signed,RingStereoSiblingPass.Branch.word,
      List.compare_cons_cons,cmp,gt]

/-- The tied constitutional rays are separated by the stereogenic-unit
classes at the heads of their profiles. Rays with strict earlier priority
need no profile for this comparison. -/
def HeadSeparated (cs : List ArmProfile) (rays : List Ray) : Prop :=
  ∀ a ∈ rays, ∀ b ∈ rays, a.atom ≠ b.atom → a.priority = b.priority →
    ∃ i j x y, a.child = some i ∧ b.child = some j ∧ cs[i]? = some x ∧ cs[j]? = some y ∧
      x.unit.value ≠ y.unit.value

private theorem separated_order (separate : HeadSeparated cs rays) :
    rayOrder? cs true rays = rayOrder? cs false rays := by
  rw [rayOrder_decompose,rayOrder_decompose]
  congr 1
  apply RingFrameTransport.mapM_congr_mem
  intro a ha
  unfold RingDonorTraversal.rank
  congr 1
  apply RingFrameTransport.mapM_congr_mem
  intro b hb
  by_cases tie : a.priority = b.priority
  · by_cases same : a.atom = b.atom
    · simp [RingDonorTraversal.cmp,tie,same]
    · obtain ⟨i,j,x,y,ai,bj,xAt,yAt,diff⟩ := separate a ha b hb same tie
      have reflected : x.reflect.unit.value ≠ y.reflect.unit.value := diff
      simp [RingDonorTraversal.cmp,tie,same,ai,bj,xAt,yAt,leading_unit diff,
        leading_unit reflected]
      rfl
  · simp [RingDonorTraversal.cmp,tie]

/-- If all earlier ties split at their first unit class, an assigned
tetrahedron has the uppercase hand of the forward carrier order. A failed
or tied forward order retains its distinct status. -/
theorem separated_labels (separate : HeadSeparated cs rays) (read : Hands) :
    Site.labels? read cs (.dependent rays) = (do
      let ranked ← rayOrder? cs false rays
      let some order := ranked | return none
      let h ← read order
      return some (.chiral h,.chiral h.swap)) := by
  have mirror := separated_order separate
  cases first : rayOrder? cs false rays with
  | none => simp [Site.labels?,mirror,first]
  | some order =>
    cases order with
    | none => simp [Site.labels?,mirror,first]
    | some order =>
      cases hand : read order with
      | none => simp [Site.labels?,mirror,first,hand]
      | some h => cases h <;> simp [Site.labels?,mirror,first,hand,RS.swap]

end Propagation

end TetraStereo.Engine.RingDonorDepth
assert_kernel_only TetraStereo.Engine.RingDonorDepth.Chain.budget
assert_kernel_only TetraStereo.Engine.RingDonorDepth.Chain.depth
assert_kernel_only TetraStereo.Engine.RingDonorDepth.counts_bound
assert_kernel_only TetraStereo.Engine.RingDonorDepth.separated_labels
