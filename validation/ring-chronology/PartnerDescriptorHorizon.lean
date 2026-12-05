import PartnerCoordinateWitness

/-! A lower bound for predicting the compiled descriptor from addressed donor Rule 1a layers. -/
namespace PartnerDescriptorHorizon
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand RingAlkeneAuxiliary
open PartnerRingTopology PartnerDonorBranches PartnerPhysicalDonorKeys PartnerClosingRay PartnerCoordinateWitness
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private projected from PartnerCopyForks
open private donorPath from PartnerHalogenSpheres
open private perm_of_cover from PartnerMolecularForkDecision

abbrev Rows := List (Nat × Table)

private def observe (d : Nat) (r : DonorRay) : Nat × Table :=
  (r.atom,(mapCanonicalAtomicLayers r.key.rule1a).take d)

/-- Atom-indexed rows, with the four physical neighbours listed in any order for each approach. -/
def Visible (n : Nat) (once high : Bool) (d : Nat) (rows : Bool → Rows) : Prop :=
  let m := molecularGraph n once high
  ∃ root, comparisonRoot? m 0 = some root ∧ ∀ right, ∃ rays,
    donorRays? m 0 (donorPath n right) (projected once root) = some rays ∧
      (rays.map (observe d)).Perm (rows right)

private def reference (n : Nat) (once : Bool) := donorRows n false true once []

private theorem same_prefix (n : Nat) (once high : Bool) (x y : Table) :
    let k := 2*n+7
    let common := (reference n once).take k
    (donorRows n high false once x).take k = common ∧
      (donorRows n high true once y).take k = common := by
  have matchRows (z w : Table) : (donorRows n high false once z).take (2*n+7) =
      (donorRows n high true once w).take (2*n+7) := by
    have rank := PartnerExactDonorDecision.matched_rows n once high z w
    cases high
    · exact rank.earlier.symm
    · exact rank.earlier
  have fixed : donorRows n high true once [] = reference n once := by cases high <;> rfl
  have left := (matchRows x []).trans (congrArg (List.take (2*n+7)) fixed)
  exact ⟨left,(matchRows x y).symm.trans left⟩

private def commonRows (n : Nat) (once : Bool) (d : Nat) (right : Bool) : Rows :=
  [(incoming n right,(reference n once).take d),(tether n,(reference n once).take d),
   (incoming n (!right),(closing n).take d),(8*n+35,([[([],1)]] : Table).take d)]

private def labelled (n : Nat) (right : Bool) (a b c h : Table) : Rows :=
  [(incoming n right,a),(tether n,b),(incoming n (!right),c),(8*n+35,h)]

private theorem layout (n : Nat) (once high right : Bool) (d : Nat) :
    ∃ root rs x y, comparisonRoot? (molecularGraph n once high) 0 = some root ∧
      donorRays? (molecularGraph n once high) 0 (donorPath n right) (projected once root) = some rs ∧
      (rs.map (observe d)).Perm (labelled n right ((donorRows n high false once x).take d)
        ((donorRows n high true once y).take d) ((closing n).take d) (([[([],1)]] : Table).take d)) := by
  obtain ⟨t,rs,ht,got,four,a,am,b,bm,aid,bid,x,y,ka,kb⟩ := physical_pair n once high once right
  obtain ⟨c,cm,h,hm,cid,hid,kc,kh⟩ := other_two n once high once right ht got
  have nd : ([a,b,c,h].map DonorRay.atom).Nodup := by
    cases right <;> simp [aid,bid,cid,hid,incoming,start,tether] <;> omega
  have order : rs.Perm [a,b,c,h] :=
    perm_of_cover (nd.of_map _) (by simpa using And.intro am (And.intro bm (And.intro cm hm))) four
  refine ⟨t,rs,x,y,ht,got,(order.map (observe d)).trans (List.Perm.of_eq ?_)⟩
  simp [labelled,observe,aid,bid,cid,hid,ka,kb,kc,kh]

/-- Both halogen placements produce identical observations at both donor occurrences through
sphere 2n+7. Atom identities and every slot within each observed layer are preserved. -/
theorem shared_prefix (n : Nat) (once high : Bool) {d : Nat} (limit : d ≤ 2*n+7) :
    Visible n once high d (commonRows n once d) := by
  obtain ⟨root,built⟩ := PartnerRootTotal.comparison_root n once high 0 (by rw [PartnerHydrogenInventory.expanded_size]; omega)
  refine ⟨root,built,?_⟩
  intro right
  obtain ⟨t,rs,x,y,ht,got,shape⟩ := layout n once high right d
  rw [built] at ht; cases ht
  obtain ⟨left,rightKey⟩ := same_prefix n once high x y
  have shorten {u v : Table} (eq : u.take (2*n+7) = v.take (2*n+7)) : u.take d = v.take d := by
    simpa only [List.take_take,Nat.min_eq_left limit] using congrArg (List.take d) eq
  exact ⟨rs,got,by simpa only [labelled,commonRows,shorten left,shorten rightKey] using shape⟩

private def keyAt (id : Nat) (rows : Rows) :=
  rows.filterMap (fun r => if r.1 = id then some r.2 else none)

/-- Decode the next sphere on one donor approach by its two physical atom IDs. -/
def classify (n : Nat) (rows : Rows) : Option StereoOutcome := do
  let [incomingKey] := keyAt (incoming n false) rows | none
  let [tetherKey] := keyAt (tether n) rows | none
  match compareTable incomingKey tetherKey with
  | .gt => return .enantiomorphicDoubleBond .seqTrans
  | .lt => return .enantiomorphicDoubleBond .seqCis
  | .eq => none

/-- One more sphere suffices, for either scaffold and any ordering of the returned rows. -/
theorem sufficient (n : Nat) (once high : Bool) {rows}
    (input : Visible n once high (2*n+8) rows) :
    classify n (rows false) = run n once high once (coordinates n once high) := by
  obtain ⟨root,built,vis⟩ := input
  obtain ⟨r,rs,x,y,hr,hk,shape⟩ := layout n once high false (2*n+8)
  obtain ⟨rs',hk',perm⟩ := vis false
  rw [built] at hr; cases hr
  rw [hk] at hk'; cases hk'
  have get (i : Nat) := (perm.symm.trans shape).filterMap (fun r => if r.1 = i then some r.2 else none)
  let a := (donorRows n high false once x).take (2*n+8)
  let b := (donorRows n high true once y).take (2*n+8)
  have first : keyAt (incoming n false) (rows false) = [a] := by
    apply List.Perm.eq_singleton
    simpa (disch := omega) [keyAt,labelled,incoming,start,tether,a,List.filterMap_cons,if_neg] using get (incoming n false)
  have second : keyAt (tether n) (rows false) = [b] := by
    apply List.Perm.eq_singleton
    simpa (disch := omega) [keyAt,labelled,incoming,start,tether,b,List.filterMap_cons,if_neg] using get (tether n)
  have rank := PartnerExactDonorDecision.matched_rows n once high x y
  rw [classify,first,second,descriptor]
  cases high
  · have cmp : compareTable a b = .lt := PartnerForkOrders.reverse_order rank.ordered
    simp [cmp,PartnerFourRayOrder.incomingWins]
  · have cmp : compareTable a b = .gt := rank.ordered
    simp [cmp,PartnerFourRayOrder.incomingWins]

/-- Even for a specified ring length and scaffold, every predictor below the deciding
sphere gives an incorrect outcome on at least one of the two placements. -/
theorem insufficient (n : Nat) (once : Bool) {d : Nat} (limit : d ≤ 2*n+7)
    (predict : LocalizedGenericMarkedRecalculation.Geometry → (Bool → Rows) → Option StereoOutcome) :
    ¬ ∀ high rows, Visible n once high d rows →
      predict (coordinates n once high) rows = run n once high once (coordinates n once high) := by
  intro fits
  have low := fits false _ (shared_prefix n once false limit)
  have high := fits true _ (shared_prefix n once true limit)
  rw [descriptor,same_coordinates] at low high
  simp only [PartnerFourRayOrder.incomingWins,beq_self_eq_true,if_true] at low high
  have impossible := low.symm.trans high
  contradiction

private def truncate (d : Nat) (row : Nat × Table) : Nat × Table := (row.1,row.2.take d)

private theorem restrict {n once high d k rows} (input : Visible n once high d rows) (le : k ≤ d) :
    Visible n once high k (fun right => (rows right).map (truncate k)) := by
  obtain ⟨root,built,views⟩ := input
  refine ⟨root,built,?_⟩
  intro right
  obtain ⟨rs,got,perm⟩ := views right
  exact ⟨rs,got,by simpa only [List.map_map,Function.comp_def,truncate,observe,List.take_take,
    Nat.min_eq_left le] using perm.map (truncate k)⟩

/-- The exact observational threshold for the compiled descriptor is the ring size minus two.
The predictor is allowed to know the ring length and scaffold and to use all coordinates. -/
theorem exact_threshold (n : Nat) (once : Bool) (d : Nat) :
    (∃ predict : LocalizedGenericMarkedRecalculation.Geometry → (Bool → Rows) → Option StereoOutcome,
      ∀ high rows, Visible n once high d rows → predict (coordinates n once high) rows =
        run n once high once (coordinates n once high)) ↔ 2*n+8 ≤ d := by
  constructor
  · rintro ⟨predict,correct⟩
    by_contra short
    exact insufficient n once (by omega : d ≤ 2*n+7) predict correct
  · intro enough
    refine ⟨fun _ rows => classify n ((rows false).map (truncate (2*n+8))),?_⟩
    intro high rows vis
    exact sufficient n once high (restrict vis enough)

/-- No fixed-depth predictor from the four addressed Rule 1a prefixes on both approaches,
even supplied ring length, scaffold and the complete coordinate map, always returns the molecular
copy-audit outcome. The policy in this experiment always matches the remote bond. -/
theorem no_fixed_horizon (d : Nat)
    (predict : Nat → Bool → LocalizedGenericMarkedRecalculation.Geometry → (Bool → Rows) → Option StereoOutcome) :
    ¬ ∀ n once high rows, Visible n once high d rows →
      predict n once (coordinates n once high) rows = run n once high once (coordinates n once high) := by
  intro fits
  exact insufficient d true (by omega : d ≤ 2*d+7) (predict d true) (fits d true)

end PartnerDescriptorHorizon
assert_kernel_only PartnerDescriptorHorizon.shared_prefix
assert_kernel_only PartnerDescriptorHorizon.no_fixed_horizon
assert_kernel_only PartnerDescriptorHorizon.insufficient
assert_kernel_only PartnerDescriptorHorizon.sufficient
assert_kernel_only PartnerDescriptorHorizon.exact_threshold
