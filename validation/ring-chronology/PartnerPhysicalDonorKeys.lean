import PartnerNearForkKeys

/-! Complete returned donor keys up to their two residual side-chain tails. -/
namespace PartnerPhysicalDonorKeys
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid RingRationalLigand
open PartnerRingTopology PartnerDonorBranches PartnerTetherForks PartnerProjectedPaths PartnerLocalPrefix
open PartnerMethyleneWalk PartnerCopyCorridor PartnerPhysicalFork PartnerNearForkKeys PartnerCorridorOrders RingAlkeneAuxiliary
open private source children cut comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private edge projected policy from PartnerCopyForks
open private select descend from PartnerMethyleneWalk
open private valid_root from PartnerProjectedPaths
open private bound from PartnerRingTopology
open private donorPath from PartnerHalogenSpheres
open private follow_append from TetraStereo.Engine.RingRawForkExchange
open private follow_reach from TetraStereo.Engine.RingInteriorCarbonRanks
open private returned_side four_rays from PartnerDonorHalogens

def donorRows (n : Nat) (high remote sup : Bool) (tail : Table) :=
  extend (n+4) (nearRows n high remote sup tail)

/-- The molecular input fixes every row except for the continuations sitting
after the first n+3 physical methylenes of the spare branches. -/
theorem physical_pair (n : Nat) (once high s right : Bool) :
    let m := molecularGraph n once high
    ∃ t rays, comparisonRoot? m 0 = some t ∧
      donorRays? m 0 (donorPath n right) (projected s t) = some rays ∧ rays.length = 4 ∧
      ∃ a ∈ rays, ∃ b ∈ rays, a.atom = incoming n right ∧ b.atom = tether n ∧
        ∃ x y, mapCanonicalAtomicLayers a.key.rule1a = donorRows n high false s x ∧
          mapCanonicalAtomicLayers b.key.rule1a = donorRows n high true once y := by
  intro m
  have inside := bound n once high
  have admit := PartnerRootTotal.admitted n once high
  obtain ⟨t,built⟩ := PartnerRootTotal.comparison_root n once high 0 inside
  let c0 : Cursor := ⟨projected s t,none⟩
  obtain ⟨rt,valid⟩ := valid_root admit.1 inside built
  have rid : source c0.tree = canonicalCenterRoot 0 := by cases t; exact rt
  have ready0 : Ready n once high c0.tree := ⟨.projection _ _ valid,rid ▸ .root,rid ▸ rfl,
    by rw [rid]; simp [canonicalCenterRoot],by rw [rid]; simp [canonicalCenterRoot]⟩
  obtain ⟨c,run,_,_,parent⟩ := projected_walk admit inside built edge (policy s) _ (donor_children n once high right).1
  change RingTwoSidedDonors.follow? (donorPath n right) c0 = some c at run
  let ax := List.range' (start n right+1) (n+3)
  have parts : donorPath n right = start n right :: (ax++[2]) := rfl
  obtain ⟨u,um,uid,ur,walkA⟩ := select (parts ▸ run)
  have startSp : Spacer n (start n right) := by cases right <;> simp [Spacer,start]
  have smallA : (source u).atom < 8*n+35 := by rw [uid]; have := startSp.2; omega
  have insideA (x) (hx : x ∈ ax) : Spacer n x := by
    obtain ⟨l,h⟩ := List.mem_range'_1.mp hx
    cases right <;> simp [start] at l h <;> constructor <;> omega
  let forkA := cut c0.tree u none
  obtain ⟨readyC,_,back,prev,armCorridor⟩ := through (c := c0.enter u) (b := forkA) ax
    (descend ready0 um ur smallA) (uid.symm ▸ startSp) rfl insideA (by omega) walkA
  have corrA : Corridor m (n+4) back forkA := by simpa [ax] using armCorridor
  obtain ⟨tailA,formA⟩ := root_cut n once high s right built um uid
  obtain ⟨par,parEq,pid,_⟩ := parent (by simp)
  have backId : (source back).atom = incoming n right := (Option.some.inj (prev.symm.trans parEq)) ▸ pid
  obtain ⟨dst,walkAll,srcB,_,_⟩ := projected_walk admit inside built edge (policy s) _ (both_arrivals n once high right).1
  change RingTwoSidedDonors.follow? (itinerary n right) c0 = some dst at walkAll
  obtain ⟨tailB,formB⟩ := tether_fork n once high s right built walkAll
  have split : itinerary n right = donorPath n right ++ (span n ++ [3]) := by simp [itinerary,donorPath,List.append_assoc]
  rw [split,follow_append,run] at walkAll
  let bx := List.range' (tether n+1) (n+3)
  have partsB : span n ++ [3] = tether n :: (bx ++ [3]) := rfl
  obtain ⟨out,om,oid,outReal,walkB⟩ := select (a := tether n) (by simpa only [partsB,Option.bind_some] using walkAll)
  have tetherSp : Spacer n (tether n) := by constructor <;> dsimp [tether] <;> omega
  have smallB : (source out).atom < 8*n+35 := by rw [oid]; dsimp [tether]; omega
  have insideB (x) (hx : x ∈ bx) : Spacer n x := by
    obtain ⟨l,h⟩ := List.mem_range'_1.mp hx
    dsimp [tether] at l h; constructor <;> omega
  obtain ⟨_,chainB,_⟩ := through (c := c.enter out) bx (descend readyC om outReal smallB) (oid.symm ▸ tetherSp)
    rfl insideB (by omega) walkB
  have corrB : Corridor m (n+4) out dst.tree := by simpa [bx] using chainB
  have total (z : CanonicalSourceTree) (hz : z ∈ c.sides) := PartnerComponentTotal.projected_side_total
    admit.1 (PartnerRootTotal.supported n once high) inside built edge (policy s) (follow_reach _ run) hz 1 c0.tree
  have left : back ∈ c.sides := by simp [Cursor.sides,prev]
  have rightMem := List.mem_append_right c.back.toList om
  obtain ⟨ka,ra⟩ := total _ left
  obtain ⟨kb,rb⟩ := total _ rightMem
  obtain ⟨rays,got⟩ := PartnerDonorHalogens.donor_read n once high right built edge (policy s)
  exact ⟨t,rays,built,got,four_rays got,_,returned_side run got left ra,_,returned_side run got rightMem rb,
    backId,oid,tailA,tailB,unique (of_key ra) (physical corrA formA),unique (of_key rb) (physical corrB formB)⟩

end PartnerPhysicalDonorKeys
assert_kernel_only PartnerPhysicalDonorKeys.physical_pair
