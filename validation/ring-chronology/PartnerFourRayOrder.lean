import PartnerClosingRay

/-! The complete production priority order at both occurrences of the tetrahedral donor. -/
namespace PartnerFourRayOrder
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand RingAlkeneAuxiliary
open PartnerRingTopology PartnerDonorBranches PartnerNearForkKeys PartnerClosingRay PartnerLocalPrefix
open PartnerSortedContexts PartnerCorridorOrders PartnerMolecularForkDecision PartnerPhysicalDonorKeys
open private stack from TetraStereo.Engine.RingRationalLigand
open private strictDonorOrder? comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private projected from PartnerCopyForks
open private donorPath from PartnerHalogenSpheres
open private rule1aValueCompareTrans from TetraStereo.OneCenter.CanonicalRule3Hierarchy
open private perm_of_cover from PartnerMolecularForkDecision
open private strict_take from TetraStereo.Engine.RingCoreDistance

private theorem near_two (n : Nat) (high remote sup : Bool) (tail : Table) :
    (nearRows n high remote sup tail).take 2 =
      [[([],6)],[([0],6),([1],6)] ++ (if sup then [] else [([2],6)])] := by
  unfold nearRows
  rw [show 2 = 1+1 from rfl,stack_take]
  have partner : (partnerRows n high remote sup).take 1 = [[([],6)]] := rfl
  have spare : (extend (n+3) tail).take 1 = [[([],6)]] := rfl
  simp only [List.map_cons,partner,spare]
  cases sup <;> rfl

private theorem above_closing (n : Nat) (high remote sup : Bool) (tail : Table) :
    compareTable (donorRows n high remote sup tail) (closing n) = .gt := by
  have first : FirstGreater 6 1 (nearRows n high remote sup tail) [[([],6)]] := by
    constructor
    · rfl
    · rw [near_two]; cases sup <;> decide
    · rw [near_two]; cases sup <;> decide
  exact (transfer first (n+4)).full

private theorem extra (n : Nat) (high l r : Bool) (x y : Table) :
    compareTable (donorRows n high l false x) (donorRows n high r true y) = .gt := by
  have first : FirstGreater 6 1 (nearRows n high l false x) (nearRows n high r true y) := by
    constructor
    · have head (remote sup : Bool) (tail : Table) : (nearRows n high remote sup tail).take 1 = [[([],6)]] := rfl
      rw [head,head]
    · rw [near_two,near_two]; decide
    · rw [near_two,near_two]; decide
  exact (transfer first (n+4)).full

private theorem before_H (x : Table) (head : x.take 1 = [[([],6)]]) : compareTable x [[([],1)]] = .gt := by
  have seen : compareTable (x.take 1) (([[([],1)]] : Table).take 1) = .gt := by rw [head]; decide
  exact (strict_take _ 1 _ _ (show compareTable _ _ ≠ .eq from seen ▸ by decide)).trans seen

private theorem exclusive {m a b} (both : donorRayBefore m a b = true) : donorRayBefore m b a ≠ true := by
  letI : Std.TransCmp compareCanonicalBranchKeys := by
    haveI : Std.TransCmp compareRule1aValue := rule1aValueCompareTrans
    have label : compareCIPAtomicLabel = Ordering.byKey canonicalLabelValue compareRule1aValue :=
      funext fun a => funext fun b => compareCIPAtomicLabel_eq_compare_labelValue a b
    unfold compareCanonicalBranchKeys compareSparseCanonicalLayers compareSparseCanonicalLayer
      compareSparseCanonicalEntry compareCanonicalPath compareRule1bRootDistance
    rw [label]; infer_instance
  intro back
  have cmp := donorRayBefore_constitution both
  have other := donorRayBefore_constitution back
  rw [Std.OrientedCmp.eq_swap (cmp := compareCanonicalBranchKeys) (a := b.key) (b := a.key),cmp] at other
  contradiction

private theorem select_order {m : RawMolecule} {rays row : List DonorRay} (member : row ⊆ rays)
    (size : rays.length = row.length) (sorted : row.Pairwise (fun a b => donorRayBefore m a b = true)) :
    strictDonorOrder? m rays = some (row.map DonorRay.atom) := by
  let before := fun a b => donorRayBefore m a b = true
  letI : Std.Antisymm before := ⟨fun _ _ h rev => False.elim (exclusive h rev)⟩
  have nd : row.Nodup := sorted.imp (by intro a b h e; subst b; exact exclusive h h)
  have perm := (perm_of_cover nd member size).symm
  have inside := List.mem_permutations'.mpr perm
  let passed := fun xs : List DonorRay => decide (xs.Pairwise before)
  have yes : passed row = true := decide_eq_true sorted
  cases h : rays.permutations'.find? passed with
  | none => exact False.elim ((List.find?_eq_none.mp h row inside) yes)
  | some found =>
    have hit := List.mem_permutations'.mp (List.mem_of_find?_eq_some h)
    have ranked : found.Pairwise before := of_decide_eq_true (show passed found = true from List.find?_some h)
    have same := (hit.trans perm.symm).eq_of_pairwise' ranked sorted
    change (rays.permutations'.find? passed).bind _ = _
    rw [h,same]; rfl

def incomingWins (once high s : Bool) := if s == once then high else once

def atomOrder (n : Nat) (right wins : Bool) :=
  (if wins then [incoming n right,tether n] else [tether n,incoming n right]) ++ [incoming n (!right),8*n+35]

/-- Read the tetrahedral donor's four physical neighbours in strict production
order, for every length, placement, direction, scaffold and target copy policy. -/
theorem order (n : Nat) (once high s right : Bool) :
    let m := molecularGraph n once high
    ∃ t, comparisonRoot? m 0 = some t ∧
      projectedDonorOrder? m 0 (donorPath n right) (projected s t) = some (atomOrder n right (incomingWins once high s)) := by
  intro m
  obtain ⟨t,rs,built,got,four,a,am,b,bm,aid,bid,x,y,ka,kb⟩ := physical_pair n once high s right
  obtain ⟨c,cm,h,hm,cid,hid,kc,kh⟩ := other_two n once high s right built got
  let key := fun u : DonorRay => mapCanonicalAtomicLayers u.key.rule1a
  have wins {u v : DonorRay} (cmp : compareTable (key u) (key v) = .gt) : donorRayBefore m u v = true := by
    change compareTable _ _ = .gt at cmp
    rw [compare_projection] at cmp
    exact (donorRayBefore_iff ..).mpr (.inl cmp)
  have ac := wins (u := a) (v := c) (by dsimp [key]; rw [ka,kc]; exact above_closing ..)
  have bc := wins (u := b) (v := c) (by dsimp [key]; rw [kb,kc]; exact above_closing ..)
  have last (v : DonorRay) (head : (key v).take 1 = [[([],6)]]) : donorRayBefore m v h = true :=
    wins (by change compareTable (key v) (mapCanonicalAtomicLayers h.key.rule1a) = .gt; rw [kh]; exact before_H _ head)
  have ah := last a (by dsimp [key]; rw [ka]; rfl)
  have bh := last b (by dsimp [key]; rw [kb]; rfl)
  have ch := last c (by dsimp [key]; rw [kc]; rfl)
  have top : if incomingWins once high s then donorRayBefore m a b = true else donorRayBefore m b a = true := by
    have matchRank := PartnerExactDonorDecision.matched_rows n once high x y
    cases once <;> cases s <;> cases high <;> apply wins <;> dsimp only [key] <;> rw [ka,kb]
    · exact FirstGreater.full (show FirstGreater 17 _ _ _ from matchRank)
    · exact FirstGreater.full (show FirstGreater 35 _ _ _ from matchRank)
    · exact extra ..
    · exact extra ..
    · exact extra ..
    · exact extra ..
    · exact FirstGreater.full (show FirstGreater 17 _ _ _ from matchRank)
    · exact FirstGreater.full (show FirstGreater 35 _ _ _ from matchRank)
  refine ⟨t,built,?_⟩
  unfold projectedDonorOrder?
  rw [got]
  cases w : incomingWins once high s <;> rw [w] at top
  · change donorRayBefore m b a = true at top
    have row := select_order (m := m) (row := [b,a,c,h]) (rays := rs)
      (by simpa using And.intro bm (And.intro am (And.intro cm hm))) four
      (by simp [List.pairwise_cons,top,bc,bh,ac,ah,ch])
    simpa [atomOrder,aid,bid,cid,hid] using row
  · change donorRayBefore m a b = true at top
    have row := select_order (m := m) (row := [a,b,c,h]) (rays := rs)
      (by simpa using And.intro am (And.intro bm (And.intro cm hm))) four
      (by simp [List.pairwise_cons,top,ac,ah,bc,bh,ch])
    simpa [atomOrder,aid,bid,cid,hid] using row
end PartnerFourRayOrder
assert_kernel_only PartnerFourRayOrder.order
