import TetraStereo.Engine.RingInteriorCarbonRanks
import TetraStereo.Engine.RingDonorPropagation
import TetraStereo.Engine.RingOccurrenceHandParity
import TetraStereo.Engine.RingDonorFrameBasis

/-! Transfer a strict constitutional quartet to the actual recursive
tetrahedral reader at a primary or interior ring occurrence. -/
namespace TetraStereo.Engine.RingStrictPathHand
open OneCenter RingAlkeneDonors RingRetainedStereoDecision RingAuxiliaryClosureChoice
open RingRawForkExchange RingRecursiveDonors
open private cmp_self cmp_strict perm_order from TetraStereo.Engine.RingDonorPropagation
open private RingDonorTraversal.rank rayOrder_decompose from TetraStereo.Engine.RingDonorTraversal
open private Site.labels? rayOrder? packProfile from TetraStereo.Engine.RingAlkeneDonors
open private needsProfile from TetraStereo.Engine.RingTwoSidedDonors
open private labelAt? from TetraStereo.Engine.RingRecursiveDonors
open private RingAlkeneAuxiliary.coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
open LocalizedGenericMarkedRecalculation (readback?)

/-- Physical carriers in descending order of earlier-rule priority. -/
def carriers (rs : List Ray) : List Nat :=
  (RingStereoSiblingPass.order Ray.priority rs).map Ray.atom

private theorem sorted_order (cs : List ArmProfile) (rev : Bool) (a b c d : Ray)
    (ab : b.priority < a.priority) (bc : c.priority < b.priority) (cd : d.priority < c.priority) :
    rayOrder? cs rev [a,b,c,d] = some (some [a.atom,b.atom,c.atom,d.atom]) := by
  obtain ⟨hab,hba⟩ := cmp_strict (cs := cs) (rev := rev) ab
  obtain ⟨hac,hca⟩ := cmp_strict (cs := cs) (rev := rev) (bc.trans ab)
  obtain ⟨had,hda⟩ := cmp_strict (cs := cs) (rev := rev) ((cd.trans bc).trans ab)
  obtain ⟨hbc,hcb⟩ := cmp_strict (cs := cs) (rev := rev) bc
  obtain ⟨hbd,hdb⟩ := cmp_strict (cs := cs) (rev := rev) (cd.trans bc)
  obtain ⟨hcd,hdc⟩ := cmp_strict (cs := cs) (rev := rev) cd
  rw [rayOrder_decompose]
  simp only [RingDonorTraversal.rank,List.mapM_cons,List.mapM_nil,cmp_self,
    hab,hba,hac,hca,had,hda,hbc,hcb,hbd,hdb,hcd,hdc]
  rfl'

private theorem order_of_distinct {rs : List Ray} (four : rs.length = 4)
    (strict : (rs.map Ray.priority).Nodup) (cs : List ArmProfile) (rev : Bool) :
    rayOrder? cs rev rs = some (some (carriers rs)) := by
  let sorted := RingStereoSiblingPass.order Ray.priority rs
  have legal := RingStereoSiblingPass.legal_order Ray.priority rs
  have perm : sorted.Perm rs := legal.perm
  have nd := (perm.map Ray.priority).nodup_iff.mpr strict
  have desc := legal.descending
  change (sorted.map Ray.priority).Pairwise (· ≥ ·) at desc
  have len := perm.length_eq.trans four
  rw [perm_order cs rev perm.symm]
  change _ = some (some (sorted.map Ray.atom))
  obtain ⟨a,b,c,d,eq⟩ : ∃ a b c d, sorted = [a,b,c,d] := by
    revert len
    generalize sorted = xs
    intro len
    cases xs with
    | nil => simp_all
    | cons a rest =>
      rcases rest with _ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨_,_⟩⟩⟩⟩ <;> simp_all
  rw [eq] at nd desc ⊢
  simp [List.pairwise_cons] at desc
  simp at nd
  exact sorted_order cs rev a b c d (by grind) (by grind) (by grind)

private theorem no_request {rs : List Ray} (strict : (rs.map Ray.priority).Nodup) (i : Nat) :
    needsProfile rs i = false := by
  by_contra! need
  obtain ⟨a,ha,ab⟩ := List.any_eq_true.mp (show needsProfile rs i = true by simpa using need)
  obtain ⟨b,hb,test⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ab).2
  obtain ⟨different,tied⟩ := Bool.and_eq_true_iff.mp test
  have eq := List.inj_on_of_nodup_map strict ha hb (beq_iff_eq.mp tied)
  simp [eq] at different

private theorem from_table {m : RawMolecule} (ok : RingAlkeneConfiguration.supported m = true)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {root path metric rs}
    (table : rawRanks? m root path metric = some rs) (strict : (rs.map Ray.priority).Nodup)
    (read : Hands) (publish : RootHand) :
    fromHands? m read root path metric publish =
      (read (carriers rs)).map (fun h => some (.chiral h,.chiral h.swap)) := by
  obtain ⟨view,tree,next⟩ := Option.bind_eq_some_iff.mp table
  obtain ⟨c,follow,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨ks,keys,ranks⟩ := Option.bind_eq_some_iff.mp next
  have four := (RingInteriorCarbonRanks.ranked_neighbors table).1
  have all := List.all_eq_true.mpr (fun b hb => beq_iff_eq.mpr (single b hb))
  simp [fromHands?,ok,all,tree,follow,labelAt?,keys,ranks,no_request strict]
  generalize c.sides.zipIdx = sides
  have emptyProfiles : ∃ profiles, (sides.mapM fun _ => (some (packProfile 0 0 [] none))) = some profiles := by
    induction sides with
    | nil => exact ⟨[],rfl⟩
    | cons x xs ih =>
      obtain ⟨ps,hps⟩ := ih
      exact ⟨packProfile 0 0 [] none :: ps,by simp [List.mapM_cons,hps]⟩
  obtain ⟨ps,produced⟩ := emptyProfiles
  rw [produced]
  change Site.labels? read ps (.dependent rs) = _
  cases hand : read (carriers rs) with
  | none => simp [Site.labels?,order_of_distinct four strict,hand]
  | some h => cases h <;> simp [Site.labels?,order_of_distinct four strict,hand,RS.swap]

/-- At every strictly ranked carbon, the recursive reader assigns the
geometric hand of the priority-ordered quartet and the opposite hand on
reflection. Missing or coplanar coordinates propagate as an undefined read. -/
theorem strict_path_hand {m : RawMolecule} (ok : RingAlkeneConfiguration.supported m = true)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {root path metric rs}
    (table : rawRanks? m root path metric = some rs) (strict : (rs.map Ray.priority).Nodup)
    (g : SpatialConfiguration) (publish : RootHand) :
    RingRecursiveDonors.fromRaw? m g root path metric publish =
      (readback? (fun i => g.positions[i]?) (carriers rs)).map (fun h => some (.chiral h,.chiral h.swap)) :=
  from_table ok single table strict _ publish

/-- On a simple bonded path to carbon the constitutional table always
exists. A strict table settles the descriptor for any coordinate table. -/
theorem physical_path {m : RawMolecule} (ok : RingAlkeneConfiguration.supported m = true)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {root} (valid : root < m.atomCount)
    (path : List Nat) (simple : (root :: path).Nodup)
    (edges : (root :: path).IsChain (fun a b => 0 < m.bondOrder a b))
    (carbon : m.atomZAt (path.getLast?.getD root) = 6) (metric : Metric) :
    ∃ rs, rawRanks? m root path metric = some rs ∧ ((rs.map Ray.priority).Nodup →
      ∀ g publish, RingRecursiveDonors.fromRaw? m g root path metric publish =
        (readback? (fun i => g.positions[i]?) (carriers rs)).map (fun h => some (.chiral h,.chiral h.swap))) := by
  obtain ⟨rs,table⟩ := (RingInteriorCarbonRanks.raw_ranks_iff_simple_carbon_path ok single valid path metric).mpr
    ⟨simple,edges,carbon⟩
  exact ⟨rs,table,strict_path_hand ok single table⟩

open private relative_readback from TetraStereo.Engine.RingOccurrenceHandParity
open private RingAlkeneConfiguration.supportedBy from TetraStereo.Engine.RingAlkeneConfiguration

/-- For two strictly ordered visits to the same physical carbon, even
relative order preserves both labels and odd relative order exchanges them.
The construction roots, distance conventions and hand policies may differ. -/
theorem same_carbon {m : RawMolecule} (ok : RingAlkeneConfiguration.supported m = true)
    (single : ∀ b ∈ m.bonds, b.kind = .single) (site : Fin m.atomCount)
    {r s : Nat} {p q : List Nat} (leftSite : p.getLast?.getD r = site) (rightSite : q.getLast?.getD s = site)
    {μ ν x y} (lx : rawRanks? m r p μ = some x) (ry : rawRanks? m s q ν = some y)
    (sx : (x.map Ray.priority).Nodup) (sy : (y.map Ray.priority).Nodup)
    (g : SpatialConfiguration) (u v : RootHand) :
    let first := RingRecursiveDonors.fromRaw? m g r p μ u
    RingRecursiveDonors.fromRaw? m g s q ν v =
      if RawMolecule.permutationIsEven (carriers x) = RawMolecule.permutationIsEven (carriers y)
      then first else first.map (Option.map Prod.swap) := by
  dsimp only
  rw [strict_path_hand ok single lx sx,strict_path_hand ok single ry sy]
  obtain ⟨len,xrow⟩ := RingInteriorCarbonRanks.ranked_neighbors lx
  obtain ⟨_,yrow⟩ := RingInteriorCarbonRanks.ranked_neighbors ry
  rw [leftSite] at xrow
  rw [rightSite] at yrow
  have xp := ((RingStereoSiblingPass.legal_order Ray.priority x).perm.map Ray.atom).trans xrow
  have yp := ((RingStereoSiblingPass.legal_order Ray.priority y).perm.map Ray.atom).trans yrow
  change (carriers x).Perm (m.writtenNeighbors site) at xp
  change (carriers y).Perm (m.writtenNeighbors site) at yp
  unfold RingAlkeneConfiguration.supported RingAlkeneConfiguration.supportedBy at ok
  simp only [Bool.and_eq_true] at ok
  have admit := m.stereochemicalAdmissible?_eq_true_iff.mp ok.1.1
  have distinct := (RawMolecule.WrittenNeighborExact.at m admit.2 site).1
  have four : (carriers x).length = 4 := xp.length_eq.trans
    (xrow.length_eq.symm.trans (by simpa only [List.length_map] using len))
  rw [relative_readback _ (xp.trans yp.symm) four (xp.nodup_iff.mpr distinct)]
  split <;> cases h : readback? (fun i => g.positions[i]?) (carriers x) with
    | none => rfl
    | some hand => cases hand <;> rfl

open private ranked_perm from TetraStereo.Engine.RingDonorFrameBasis

/-- Once the two complete production rankings return strict orders, their
relative permutation alone determines uppercase or lowercase at this site.
Both orders may involve comparisons through the later stereochemical rules. -/
theorem site_casing {rs : List Ray} (four : rs.length = 4) (distinct : (rs.map Ray.atom).Nodup)
    (cs : List ArmProfile) {f r : List Nat} (forward : rayOrder? cs false rs = some (some f))
    (reflected : rayOrder? cs true rs = some (some r)) (g : LocalizedGenericMarkedRecalculation.Geometry) :
    Site.labels? (readback? g) cs (.dependent rs) =
      (readback? g f).map fun h =>
        if RawMolecule.permutationIsEven f = RawMolecule.permutationIsEven r
        then some (.chiral h,.chiral h.swap)
        else some (.pseudoasymmetric (pseudoRSOfRS h),.pseudoasymmetric (pseudoRSOfRS h)) := by
  have fp := ranked_perm forward
  have rp := ranked_perm reflected
  have len := fp.length_eq.trans (by simpa using four : (rs.map Ray.atom).length = 4)
  have transport := relative_readback g (fp.trans rp.symm) len (fp.nodup_iff.mpr distinct)
  by_cases sign : RawMolecule.permutationIsEven f = RawMolecule.permutationIsEven r
  · rw [if_pos sign] at transport
    cases h : readback? g f with
    | none => simp [Site.labels?,forward,reflected,transport,h]
    | some hand => cases hand <;> simp [Site.labels?,forward,reflected,transport,h,sign,RS.swap]
  · rw [if_neg sign] at transport
    cases h : readback? g f with
    | none => simp [Site.labels?,forward,reflected,transport,h]
    | some hand => cases hand <;> simp [Site.labels?,forward,reflected,transport,h,sign,RS.swap]

open private RingRecursiveDonors.mark? RingRecursiveDonors.profileIn? RingRecursiveDonors.Ranked.profile
  from TetraStereo.Engine.RingRecursiveDonors
open private RingAlkeneAuxiliary.source from TetraStereo.Engine.RingAlkeneAuxiliary

/-- The exact rays and profiles passed to the final comparison by the
recursive evaluator. Each demanded arm runs in its original occurrence tree. -/
private def comparedSite? (m : RawMolecule) (read : Hands) (root : Nat) (path : List Nat)
    (metric : Metric) (publish : RootHand) : Option (List Ray × List ArmProfile) := do
  guard (RingAlkeneConfiguration.supported m && m.bonds.all (·.kind == ParsedBondKind.single))
  let view ← RingAlkeneAuxiliary.coreTree? m root []
  let c ← RingTwoSidedDonors.follow? path ⟨view,none⟩
  let rays ← ranks? (← keysAt? m root path metric view c)
  let dist := distance? metric view (RingAlkeneAuxiliary.source c.tree).history
  let fuel := 2*m.atomCount+3
  let profiles ← c.sides.zipIdx.mapM fun (s,i) => do
    if !needsProfile rays i then return packProfile 0 0 [] none
    let marked ← RingRecursiveDonors.mark? m root metric publish view read fuel (enterSide c s)
    let ranked ← RingRecursiveDonors.profileIn? m dist fuel 1 marked
    return RingRecursiveDonors.Ranked.profile ranked 0 0
  return (rays,profiles)

private theorem compared_site_read (m : RawMolecule) (read : Hands) (root : Nat) (path : List Nat)
    (metric : Metric) (publish : RootHand) :
    fromHands? m read root path metric publish =
      (comparedSite? m read root path metric publish).bind
        (fun (rs,cs) => Site.labels? read cs (.dependent rs)) := by
  simp only [fromHands?,labelAt?,comparedSite?,bind,pure,Option.bind_assoc,Option.bind_some]

/-- Forward and reflected carrier orders of a raw recursive query. A tied
order is recorded as an inner none. An unavailable comparison is outer none. -/
def carrierOrders? (m : RawMolecule) (g : SpatialConfiguration) (root : Nat) (path : List Nat)
    (metric : Metric) (publish : RootHand) : Option (Option (List Nat) × Option (List Nat)) := do
  let (rs,cs) ← comparedSite? m (readback? (fun i => g.positions[i]?)) root path metric publish
  return (← rayOrder? cs false rs,← rayOrder? cs true rs)

private theorem compared_table {m read root path metric publish rs cs}
    (compared : comparedSite? m read root path metric publish = some (rs,cs)) :
    rawRanks? m root path metric = some rs := by
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp compared
  obtain ⟨view,viewRead,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨c,follow,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨ks,keys,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨rays,ranks,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨ps,_,done⟩ := Option.bind_eq_some_iff.mp next
  cases done
  simp [rawRanks?,viewRead,follow,keys,ranks]

/-- At every recursive query with two strict carrier orders, in every ring
topology accepted by this reader, one geometric hand and the relative
permutation determine the complete original/reflected descriptor pair. -/
theorem raw_casing {m : RawMolecule} {g : SpatialConfiguration} {root path metric publish f r}
    (orders : carrierOrders? m g root path metric publish = some (some f,some r)) :
    RingRecursiveDonors.fromRaw? m g root path metric publish =
      (readback? (fun i => g.positions[i]?) f).map fun h =>
        if RawMolecule.permutationIsEven f = RawMolecule.permutationIsEven r
        then some (.chiral h,.chiral h.swap)
        else some (.pseudoasymmetric (pseudoRSOfRS h),.pseudoasymmetric (pseudoRSOfRS h)) := by
  obtain ⟨⟨rs,cs⟩,site,next⟩ := Option.bind_eq_some_iff.mp orders
  obtain ⟨_,forward,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,reflected,done⟩ := Option.bind_eq_some_iff.mp next
  cases done
  obtain ⟨len,perm⟩ := RingInteriorCarbonRanks.ranked_neighbors (compared_table site)
  obtain ⟨_,gate,_⟩ := Option.bind_eq_some_iff.mp site
  simp [guard] at gate
  obtain ⟨ok,bonds⟩ := gate
  have table := compared_table site
  obtain ⟨_,tree,_⟩ := Option.bind_eq_some_iff.mp table
  unfold RingAlkeneAuxiliary.coreTree? at tree
  obtain ⟨_,rootGuard,_⟩ := Option.bind_eq_some_iff.mp tree
  simp [guard] at rootGuard
  have carbon := ((RingInteriorCarbonRanks.raw_ranks_iff_simple_carbon_path ok bonds rootGuard.1 path metric).mp ⟨rs,table⟩).2.2
  have valid : path.getLast?.getD root < m.atomCount := by
    by_contra! outside
    have miss : m.atomAt? (path.getLast?.getD root) = none := by
      rw [RawMolecule.atomAt?,RingHydrogenCompletion.listGet?_eq_getElem?]
      exact List.getElem?_eq_none outside
    simp [RawMolecule.atomZAt,miss] at carbon
  have distinct := (RawMolecule.WrittenNeighborExact.at m rootGuard.2.2 ⟨_,valid⟩).1
  unfold RingRecursiveDonors.fromRaw?
  rw [compared_site_read,site]
  exact site_casing len (perm.nodup_iff.mpr distinct) cs forward reflected _

/-- Read a tetrahedral descriptor from the two resolved orders. A tie in
both rankings gives an unassigned site. Missing data and a one-sided tie
propagate as an unavailable reading. -/
def descriptorOfOrders (g : SpatialConfiguration) :
    Option (Option (List Nat) × Option (List Nat)) → Option (Option RingNestedActivePair.Labels)
  | some (none,none) => some none
  | some (some f,some r) =>
    (readback? (fun i => g.positions[i]?) f).map fun h =>
      if RawMolecule.permutationIsEven f = RawMolecule.permutationIsEven r
      then some (.chiral h,.chiral h.swap)
      else some (.pseudoasymmetric (pseudoRSOfRS h),.pseudoasymmetric (pseudoRSOfRS h))
  | _ => none

/-- Exact factorization of the raw evaluator, including each refusal,
strict assignment, complete tie and degenerate coordinate read. -/
theorem from_orders (m : RawMolecule) (g : SpatialConfiguration) (root : Nat)
    (path : List Nat) (metric : Metric) (publish : RootHand) :
    RingRecursiveDonors.fromRaw? m g root path metric publish =
      descriptorOfOrders g (carrierOrders? m g root path metric publish) := by
  let read := readback? fun i => g.positions[i]?
  cases site : comparedSite? m read root path metric publish with
  | none =>
    unfold RingRecursiveDonors.fromRaw?
    rw [compared_site_read]
    dsimp only [read] at site
    simp [carrierOrders?,site,descriptorOfOrders]
  | some data =>
    obtain ⟨rs,cs⟩ := data
    have result : RingRecursiveDonors.fromRaw? m g root path metric publish =
        Site.labels? read cs (.dependent rs) := by
      unfold RingRecursiveDonors.fromRaw?
      rw [compared_site_read]
      change (comparedSite? m read root path metric publish).bind _ = _
      rw [site]; rfl
    have orders : carrierOrders? m g root path metric publish = (do
        return (← rayOrder? cs false rs,← rayOrder? cs true rs)) := by
      unfold carrierOrders?
      change (comparedSite? m read root path metric publish).bind _ = _
      rw [site]; rfl
    rw [orders]
    cases f : rayOrder? cs false rs with
    | none => simp [result,Site.labels?,f,descriptorOfOrders]
    | some o =>
      cases r : rayOrder? cs true rs with
      | none => simp [result,Site.labels?,f,r,descriptorOfOrders]
      | some t =>
        cases o with
        | none => cases t <;> simp [result,Site.labels?,f,r,descriptorOfOrders]
        | some first =>
          cases t with
          | none => simp [result,Site.labels?,f,r,descriptorOfOrders]
          | some second =>
            have both : carrierOrders? m g root path metric publish = some (some first,some second) := by
              rw [orders]; simp [f,r]
            exact raw_casing both

end TetraStereo.Engine.RingStrictPathHand
assert_kernel_only TetraStereo.Engine.RingStrictPathHand.strict_path_hand
assert_kernel_only TetraStereo.Engine.RingStrictPathHand.same_carbon
assert_kernel_only TetraStereo.Engine.RingStrictPathHand.physical_path
assert_kernel_only TetraStereo.Engine.RingStrictPathHand.site_casing
assert_kernel_only TetraStereo.Engine.RingStrictPathHand.raw_casing
assert_kernel_only TetraStereo.Engine.RingStrictPathHand.from_orders
