import PartnerDonorHorizon

/-! Full keys of the two other donor ligands, including the return to atom 0. -/
namespace PartnerClosingRay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid RingRationalLigand RingAlkeneAuxiliary
open PartnerRingTopology PartnerDonorBranches PartnerProjectedPaths PartnerMethyleneWalk PartnerPhysicalFork
open PartnerCorridorOrders PartnerLocalPrefix PartnerCopyCorridor
open private source children comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private edge policy projected from PartnerCopyForks
open private valid_root layout keep projected_sources from PartnerProjectedPaths
open private select descend raw_hydrogen from PartnerMethyleneWalk
open private ready_walk from PartnerPendantPaths
open private core_carbon from PartnerForkLabels
open private leaf from PartnerCorridorOrders
open private donor_counts from PartnerDonorBranches
open private bound from PartnerRingTopology
open private follow_append from TetraStereo.Engine.RingRawForkExchange
open private follow_reach from TetraStereo.Engine.RingInteriorCarbonRanks
open private donorPath from PartnerHalogenSpheres
open private returned_side from PartnerDonorHalogens
open private stack from TetraStereo.Engine.RingRationalLigand

private theorem ring_member {m t q d} (view : View m t) (raw : q ∈ m.canonicalChildren (source t))
    (tag : q.provenance = .ringDuplicate d) : ∃ u ∈ children t, source u = q := by
  cases view with
  | original ok => exact List.mem_map.mp ((layout ok).1.mem_iff.mpr raw)
  | @projection core policy t ok =>
    obtain ⟨p,cs⟩ := t
    have arr := ((layout ok).1.filter (keep core policy p)).mem_iff.mpr
      (List.mem_filter.mpr ⟨raw,by simp [keep,tag]⟩)
    change q ∈ (cs.toList.map source).filter (keep core policy p) at arr
    rw [← projected_sources] at arr
    exact List.mem_map.mp arr

def closing (n : Nat) := extend (n+4) [[([],6)]]

theorem other_two (n : Nat) (once high s right : Bool) {t rays}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some t)
    (got : donorRays? (molecularGraph n once high) 0 (donorPath n right) (projected s t) = some rays) :
    ∃ a ∈ rays, ∃ h ∈ rays, a.atom = incoming n (!right) ∧ h.atom = 8*n+35 ∧
      mapCanonicalAtomicLayers a.key.rule1a = closing n ∧ mapCanonicalAtomicLayers h.key.rule1a = [[([],1)]] := by
  let m := molecularGraph n once high
  let v := projected s t
  let c₀ : Cursor := ⟨v,none⟩
  let startB := start n (!right)
  let xs := (List.range' (startB+1) (n+2)).reverse
  have admit := PartnerRootTotal.admitted n once high
  have inside := bound n once high
  obtain ⟨root,valid⟩ := valid_root admit.1 inside built
  have rid : source c₀.tree = canonicalCenterRoot 0 := by cases t; exact root
  have r₀ : Ready n once high c₀.tree := ⟨.projection _ _ valid,rid ▸ .root,rid ▸ rfl,
    by rw [rid]; simp [canonicalCenterRoot],by rw [rid]; simp [canonicalCenterRoot]⟩
  obtain ⟨c,run,idC,_,_⟩ := projected_walk admit inside built edge (policy s) _ (donor_children n once high right).1
  change RingTwoSidedDonors.follow? (donorPath n right) c₀ = some c at run
  have atC : (source c.tree).atom = 2 := idC ▸ rfl
  have old (a) (mem : a ∈ donorPath n right) : a < 8*n+35 := by
    cases right <;> simp [donorPath,arm,start,List.mem_range'_1] at mem <;> omega
  have rC := ready_walk _ r₀ old run
  obtain ⟨_,hslot,offset⟩ := donor_counts n once high
  obtain ⟨hyd,hm,hid,lab,ends⟩ := raw_hydrogen rC (by rw [atC]; omega) 0 (by rw [atC,hslot]; decide)
  rw [atC,offset] at hid
  obtain ⟨arrive,copyIn,copyEnd,_⟩ := whole_ring_return n once high right
  obtain ⟨last,walk,src,view,_⟩ := projected_walk admit inside built edge (policy s) _ arrive
  have pathEq : arm n right ++ 2 :: (arm n (!right)).reverse =
      donorPath n right ++ incoming n (!right) :: (xs ++ [startB]) := by
    have split : arm n (!right) = startB :: (List.range' (startB+1) (n+2) ++ [incoming n (!right)]) := by
      change startB :: List.range' (startB+1) (n+3) = _
      simp only [List.range'_concat (n := n+2),Nat.one_mul]
      simp [incoming,startB,Nat.add_assoc,Nat.add_comm 1]
    simp [split,xs,donorPath,List.append_assoc]
  change RingTwoSidedDonors.follow? (arm n right ++ 2 :: (arm n (!right)).reverse) c₀ = some last at walk
  rw [pathEq,follow_append,run,Option.bind_some] at walk
  obtain ⟨u,um,uid,ur,go⟩ := select walk
  have rangeSp (a : Nat) (lo : startB ≤ a) (hi : a < startB+(n+4)) : Spacer n a := by
    cases right <;> simp [startB,start] at lo hi <;> constructor <;> omega
  have firstSp := rangeSp (incoming n (!right)) (by simp [incoming,startB]) (by simp [incoming,startB])
  have oldU : (source u).atom < 8*n+35 := by rw [uid]; have := firstSp.2; omega
  have midSp (a) (ha : a ∈ xs) : Spacer n a := by
    simp only [xs,List.mem_reverse,List.mem_range'_1] at ha
    apply rangeSp <;> omega
  have finalSp := rangeSp startB (by omega) (by omega)
  obtain ⟨readyLast,chain,_⟩ := through (c := c.enter u) xs (descend rC um ur oldU) (uid.symm ▸ firstSp) rfl midSp
    (by have := finalSp.2; omega) go
  obtain ⟨dup,dm,dupId⟩ := ring_member view (src.symm ▸ copyIn) (by rfl)
  have zero : (source dup).atom = 0 := dupId ▸ rfl
  have lastId : (source last.tree).atom = startB := src ▸ rfl
  obtain ⟨carbon,h,j,lay,hl,he,jl,je⟩ := step readyLast (lastId.symm ▸ finalSp) dm (by rw [zero]; omega)
  obtain ⟨⟨keep,_,perm⟩,_⟩ := view_layout ((view_layout view).2 dup dm)
  rw [dupId,copyEnd,List.filter_nil] at perm
  have terminal : children dup = [] := by simpa using perm.eq_nil
  have copyKey : Realizes m dup (stack 6 []) := by
    apply assemble _ (terminal ▸ List.Perm.nil) .nil
    have z := core_carbon n once high 0 (by decide)
    simp [dupId,m,canonicalRule1aLabelAuthoritative?,z,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator]
  have frame : Corridor m 1 last.tree dup := .spacer carbon lay (.atFork _) hl he jl je
  have ck := physical chain (physical frame copyKey)
  have unfoldExtend (k : Nat) (rows : Table) : extend k (extend 1 rows) = extend (k+1) rows := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [extend] at ih ⊢; rw [ih]
  have actual : Realizes m u (closing n) := by simpa [xs,closing,unfoldExtend] using ck
  have finish (z : CanonicalSourceTree) (member : z ∈ children c.tree) {tab : Table} (key : Realizes m z tab) :
      ∃ a ∈ rays, a.atom = (source z).atom ∧ mapCanonicalAtomicLayers a.key.rule1a = tab := by
    have inSides := List.mem_append_right c.back.toList member
    obtain ⟨k,r⟩ := PartnerComponentTotal.projected_side_total admit.1 (PartnerRootTotal.supported n once high)
      inside built edge (policy s) (follow_reach _ run) inSides 1 v
    exact ⟨_,returned_side run got inSides r,rfl,unique (of_key r) key⟩
  obtain ⟨a,ma,ia,ka⟩ := finish u um actual
  obtain ⟨h,mh,ih,kh⟩ := finish hyd hm (leaf lab ends)
  exact ⟨a,ma,h,mh,ia.trans uid,ih.trans hid,ka,kh⟩
end PartnerClosingRay
assert_kernel_only PartnerClosingRay.other_two
