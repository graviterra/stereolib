import PartnerNuclearCuts
import PartnerNearPlan
import TetraStereo.Examples.CumuleneRingDonorOrder

/-! The actual shared-bond compiler on all lengths of the two shared-donor scaffolds. -/
namespace PartnerCompiledOrder
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand RingAlkeneAuxiliary RingDonorCentroid
open PartnerRingTopology PartnerFourRayOrder PartnerArmDonorRecords PartnerPhysicalDonorKeys PartnerClosingRay
open PartnerSortedContexts PartnerDonorBranches
open private comparisonRoot? incidentAt? tetraOrderIn? source forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private compile? from TetraStereo.Engine.RingMonoalkeneCopyAudit
open private before_H above_closing extra from PartnerFourRayOrder
open private perm_of_cover from PartnerMolecularForkDecision
open private projected edge policy from PartnerCopyForks
open private bound from PartnerRingTopology
open private donorPath from PartnerHalogenSpheres
open private follow_reach from TetraStereo.Engine.RingInteriorCarbonRanks
open private readSide from PartnerComponentTotal
open private project_mapM from TetraStereo.Engine.RingRationalLigand
open private recover_sort from TetraStereo.Examples.CumuleneRingDonorOrder
open private instTransCmpTableCompareTable from TetraStereo.Engine.RingRationalLigand

private abbrev Row := Nat × Table
private abbrev senior (a b : Row) := compareTable a.2 b.2 = .gt
private abbrev ray (r : DonorRay) : Row := (r.atom,mapCanonicalAtomicLayers r.key.rule1a)
private abbrev beforeRow (a b : Row) := compareTable a.2 b.2 != .lt

private def decode {α : Type} (cmp : α → α → Ordering) : List (Nat × α) → Option (List Nat)
  | [a,b,c,d] => do
    guard (cmp a.2 b.2 == .gt && cmp b.2 c.2 == .gt && cmp c.2 d.2 == .gt)
    return [a.1,b.1,c.1,d.1]
  | _ => none

private abbrev chargeCmp := compareSparseCanonicalLayers compareCIPAtomicLabel
private abbrev projectRow (p : Nat × RingAlkeneLocality.Layers) : Row := (p.1,mapCanonicalAtomicLayers p.2)

private theorem sort_map {α β : Type} (f : α → β) (le : α → α → Bool) (rel : β → β → Bool)
    (ok : ∀ a b, rel (f a) (f b) = le a b) (xs : List α) :
    (sortDescBy le xs).map f = sortDescBy rel (xs.map f) := by
  have insert (a : α) (ys : List α) :
      (insertDescBy le a ys).map f = insertDescBy rel (f a) (ys.map f) := by
    induction ys with
    | nil => rfl
    | cons b ys ih => cases h : le a b <;> simp [insertDescBy,ok,h,ih]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortDescBy,insert,ih]

private theorem decoded (xs : List (Nat × RingAlkeneLocality.Layers)) :
    decode chargeCmp (sortDescBy (fun a b => chargeCmp a.2 b.2 != .lt) xs) =
      decode compareTable (sortDescBy beforeRow (xs.map projectRow)) := by
  rw [← sort_map projectRow (fun a b => chargeCmp a.2 b.2 != .lt) beforeRow (fun _ _ => by simp [beforeRow,chargeCmp,compare_projection])]
  generalize sortDescBy _ xs = ys
  rcases ys with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,es⟩⟩⟩⟩⟩ <;>
    simp [decode,projectRow,compare_projection,chargeCmp]

attribute [local instance] instTransCmpTableCompareTable

set_option maxHeartbeats 800000 in
private theorem strict_rows (n : Nat) (once high s right : Bool) :
    let m := molecularGraph n once high
    ∃ t rs row, comparisonRoot? m 0 = some t ∧ donorRays? m 0 (donorPath n right) (projected s t) = some rs ∧
      (rs.map ray).Perm row ∧ row.Pairwise senior ∧ row.length = 4 ∧
      row.map Prod.fst = atomOrder n right (incomingWins once high s) := by
  intro m
  obtain ⟨t,rs,built,got,four,a,am,b,bm,aid,bid,x,y,ka,kb⟩ := physical_pair n once high s right
  obtain ⟨c,cm,h,hm,cid,hid,kc,kh⟩ := other_two n once high s right built got
  have ac : senior (ray a) (ray c) := by dsimp only [senior,ray]; rw [ka,kc]; exact above_closing ..
  have bc : senior (ray b) (ray c) := by dsimp only [senior,ray]; rw [kb,kc]; exact above_closing ..
  have last (v : DonorRay) (head : (ray v).2.take 1 = [[([],6)]]) : senior (ray v) (ray h) := by
    dsimp only [senior,ray]; rw [kh]; exact before_H _ head
  have ah := last a (by dsimp only [ray]; rw [ka]; rfl)
  have bh := last b (by dsimp only [ray]; rw [kb]; rfl)
  have ch := last c (by dsimp only [ray]; rw [kc]; rfl)
  have top : if incomingWins once high s then senior (ray a) (ray b) else senior (ray b) (ray a) := by
    have matchRank := PartnerExactDonorDecision.matched_rows n once high x y
    cases once <;> cases s <;> cases high <;> dsimp only [senior,ray,incomingWins] <;> rw [ka,kb]
    · exact FirstGreater.full (show FirstGreater 17 _ _ _ from matchRank)
    · exact FirstGreater.full (show FirstGreater 35 _ _ _ from matchRank)
    · exact extra ..
    · exact extra ..
    · exact extra ..
    · exact extra ..
    · exact FirstGreater.full (show FirstGreater 17 _ _ _ from matchRank)
    · exact FirstGreater.full (show FirstGreater 35 _ _ _ from matchRank)
  have perm (row : List DonorRay) (mem : row ⊆ rs) (len : row.length = 4)
      (ord : (row.map ray).Pairwise senior) : (rs.map ray).Perm (row.map ray) := by
    have nd : (row.map ray).Nodup := ord.imp (by
      intro a b h eq
      subst b
      change compareTable a.2 a.2 = .gt at h
      rw [show compareTable a.2 a.2 = .eq from Std.ReflCmp.compare_self] at h
      contradiction)
    exact (perm_of_cover (nd.of_map _) mem (four.trans len.symm)).map ray
  cases w : incomingWins once high s <;> rw [w] at top
  · change senior (ray b) (ray a) at top
    have ord : ([b,a,c,h].map ray).Pairwise senior := by
      simp [List.pairwise_cons]; exact ⟨⟨top,bc,bh⟩,⟨ac,ah⟩,ch⟩
    exact ⟨t,rs,_,built,got,perm _ (by simpa using And.intro bm (And.intro am (And.intro cm hm))) rfl ord,ord,rfl,
      by simp [atomOrder,ray,aid,bid,cid,hid]⟩
  · change senior (ray a) (ray b) at top
    have ord : ([a,b,c,h].map ray).Pairwise senior := by
      simp [List.pairwise_cons]; exact ⟨⟨top,ac,ah⟩,⟨bc,bh⟩,ch⟩
    exact ⟨t,rs,_,built,got,perm _ (by simpa using And.intro am (And.intro bm (And.intro cm hm))) rfl ord,ord,rfl,
      by simp [atomOrder,ray,aid,bid,cid,hid]⟩

private theorem read_order {row : List Row} (ord : row.Pairwise senior) (four : row.length = 4) :
    decode compareTable row = some (row.map Prod.fst) := by
  rcases row with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,es⟩⟩⟩⟩⟩ <;> simp_all [List.pairwise_cons,senior,decode]

theorem donor_order (n : Nat) (once high s right : Bool) :
    let m := molecularGraph n once high
    ∃ t, comparisonRoot? m 0 = some t ∧ tetraOrderIn? m (projected s t) (donorNode n right) =
      some (atomOrder n right (incomingWins once high s)) := by
  intro m
  obtain ⟨t,rs,row,built,got,perm,ord,len,ids⟩ := strict_rows n once high s right
  obtain ⟨t',built',all⟩ := PartnerNuclearCuts.all_sides n once high (bound n once high)
  rw [built] at built'; cases built'
  let view := projected s t
  let path := donorPath n right
  let d := 2*m.atomCount+3
  let charges (u : CanonicalSourceTree) := ((source u).atom,RingAlkeneLocality.atomicLayers m d (forwardTree u))
  have walk := RingTwoSidedDonors.follow_incident path (⟨view,none⟩ : Cursor)
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨ss,hs,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,reads⟩ := Option.bind_eq_some_iff.mp rest
  change incidentAt? path none view = some ss at hs
  rw [hs] at walk
  obtain ⟨c,hc,sides⟩ := Option.map_eq_some_iff.mp walk
  subst ss
  have rows := project_mapM ray reads (g := fun u => some (projectRow (charges u))) (by
    intro u hu r hr
    obtain ⟨k,hk,eq⟩ := Option.bind_eq_some_iff.mp hr
    cases eq
    obtain ⟨key,hkey,label⟩ := all edge (policy s) c (follow_reach _ hc) u hu 1 view
    have same : key = k := Option.some.inj (hkey.symm.trans hk)
    subst key
    exact congrArg some (congrArg (Prod.mk (source u).atom) label))
  have pureMap := List.mapM_pure (m := Option) (l := c.sides) (f := fun u => projectRow (charges u))
  have rowsEq : (c.sides.map charges).map projectRow = rs.map ray := by
    rw [List.map_map]
    exact Option.some.inj (pureMap.symm.trans rows)
  have sorted := recover_sort beforeRow _ _ (rowsEq ▸ perm) (ord.imp (by
    intro a b h
    change compareTable a.2 b.2 = .gt at h
    have rev := Std.OrientedCmp.eq_swap (cmp := compareTable) (a := b.2) (b := a.2)
    simp [beforeRow,rev,h]))
  refine ⟨t,built,?_⟩
  have history : (donorNode n right).history.reverse.tail = path := by simp [path,donorPath,donorNode]
  dsimp only [view] at hs
  simp only [tetraOrderIn?,history,hs,bind,Option.bind_some]
  let ranked := sortDescBy (fun (a b : Nat × RingAlkeneLocality.Layers) => chargeCmp a.2 b.2 != .lt) (c.sides.map charges)
  have answer : decode chargeCmp ranked = some (atomOrder n right (incomingWins once high s)) := by
    dsimp only [ranked]
    rw [decoded,sorted,read_order ord len,ids]
  generalize hr : sortDescBy (fun (a b : Nat × RingAlkeneLocality.Layers) => chargeCmp a.2 b.2 != .lt)
    (c.sides.map charges) = ys
  dsimp only [ranked] at answer
  rw [hr] at answer
  rcases ys with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,es⟩⟩⟩⟩⟩ <;> exact answer

/-- The copy-audit compiler constructs the complete target plan at every ring length. -/
theorem compiled (n : Nat) (once high s : Bool) :
    compile? (molecularGraph n once high) 0 1 s = some (.shared ⟨PartnerBondFrame.axis n,2,n+5,
      atomOrder n false (incomingWins once high s),atomOrder n true (incomingWins once high s)⟩) := by
  obtain ⟨t,ht,l⟩ := donor_order n once high s false
  obtain ⟨u,hu,r⟩ := donor_order n once high s true
  rw [ht] at hu; cases hu
  exact PartnerNearPlan.compiled_of_orders n once high s ht l r

/-- The coordinate readback and copy-policy law now hold for the compiled molecular input. -/
theorem readback (n : Nat) (once high s : Bool) (g : LocalizedGenericMarkedRecalculation.Geometry) :
    (compile? (molecularGraph n once high) 0 1 s).bind (BondPlan.outcome? g) =
      PartnerBondFrame.outcome? n once high s g := by
  rw [compiled,PartnerBondFrame.outcome?,PartnerBondFrame.frame_total]
  rfl

theorem copy_treatments (n : Nat) (once high : Bool) (g : LocalizedGenericMarkedRecalculation.Geometry) :
    let run := fun s => (compile? (molecularGraph n once high) 0 1 s).bind (BondPlan.outcome? g)
    run true = (if high == once then run false else
      (run false).map RingMonoalkeneReport.Exocyclic.reflectBondOutcome) := by
  dsimp only
  simp only [readback]
  exact PartnerBondFrame.copy_treatments n once high g

end PartnerCompiledOrder
assert_kernel_only PartnerCompiledOrder.donor_order
assert_kernel_only PartnerCompiledOrder.compiled
assert_kernel_only PartnerCompiledOrder.readback
assert_kernel_only PartnerCompiledOrder.copy_treatments
