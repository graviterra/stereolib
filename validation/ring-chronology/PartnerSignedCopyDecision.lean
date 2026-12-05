import PartnerMethyleneWalk

/-! Exact length and sign of the copy-mismatch decision on every written ring. -/
namespace PartnerSignedCopyDecision
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid RingRationalLigand
open PartnerRingTopology PartnerDonorBranches PartnerTetherForks PartnerProjectedPaths PartnerLocalPrefix
open PartnerCopyCorridor PartnerMethyleneWalk RingAlkeneAuxiliary
open private source children cut comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private root_cut_table remote_table edge projected policy Fixed fixed_walk forkTable from PartnerCopyForks
open private select descend from PartnerMethyleneWalk
open private valid_root from PartnerProjectedPaths
open private readSide from PartnerComponentTotal
open private bound from PartnerRingTopology
open private donorPath from PartnerHalogenSpheres
open private follow_append from TetraStereo.Engine.RingRawForkExchange
open private follow_reach from TetraStereo.Engine.RingInteriorCarbonRanks
open private returned_side four_rays from PartnerDonorHalogens
open private atom tailRows read_corridor tip common tip_order skip_rows from PartnerCopyCorridor

/-- Both prefixes of the complete returned keys, through sphere n+6. The last
row records the two common carbon children and the optional third carbon. -/
theorem molecular_prefix (n : Nat) (once high s right : Bool) :
    let m := molecularGraph n once high
    ∃ t rays, comparisonRoot? m 0 = some t ∧
      donorRays? m 0 (donorPath n right) (projected s t) = some rays ∧ rays.length = 4 ∧
      ∃ a ∈ rays, ∃ b ∈ rays, a.atom = incoming n right ∧ b.atom = tether n ∧
        (mapCanonicalAtomicLayers a.key.rule1a).take (n+6) = atom 6 :: tailRows (n+4) s ∧
        (mapCanonicalAtomicLayers b.key.rule1a).take (n+6) = atom 6 :: tailRows (n+4) once := by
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
  have obsA := root_cut_table n once high s built um
  obtain ⟨par,parEq,pid,_⟩ := parent (by simp)
  have backId : (source back).atom = incoming n right := (Option.some.inj (prev.symm.trans parEq)) ▸ pid
  obtain ⟨dst,walkAll,srcB,_,_⟩ := projected_walk admit inside built edge (policy s) _ (both_arrivals n once high right).1
  change RingTwoSidedDonors.follow? (itinerary n right) c0 = some dst at walkAll
  have fixed : Fixed m s c0.tree := Or.inr ⟨t,valid,rfl⟩
  have obsB := remote_table n once high s right (fixed_walk _ fixed walkAll) srcB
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
    backId,oid,Option.some.inj ((prefix_of_component ra _).symm.trans (read_corridor corrA obsA)),
    Option.some.inj ((prefix_of_component rb _).symm.trans (read_corridor corrB obsB))⟩

open private strict_take from TetraStereo.Engine.RingCoreDistance

/-- The first n+5 spheres always tie. At sphere n+6, a copy mismatch decides
in favour of the three-carbon fork. Matching copy policies still tie. -/
theorem copy_decision (n : Nat) (once high s right : Bool) :
    let m := molecularGraph n once high
    ∃ t rays, comparisonRoot? m 0 = some t ∧
      donorRays? m 0 (donorPath n right) (projected s t) = some rays ∧ rays.length = 4 ∧
      ∃ a ∈ rays, ∃ b ∈ rays, a.atom = incoming n right ∧ b.atom = tether n ∧
        let x := mapCanonicalAtomicLayers a.key.rule1a
        let y := mapCanonicalAtomicLayers b.key.rule1a
        x.take (n+5) = y.take (n+5) ∧
        (s = once → x.take (n+6) = y.take (n+6)) ∧
        (s ≠ once → let o := if once then Ordering.gt else .lt
          compareTable (x.take (n+6)) (y.take (n+6)) = o ∧
          compareSparseCanonicalLayers compareCIPAtomicLabel a.key.rule1a b.key.rule1a = o ∧
          donorRayBefore m a b = once) := by
  obtain ⟨t,rays,built,got,four,a,ma,b,mb,aid,bid,pa,pb⟩ := molecular_prefix n once high s right
  obtain ⟨xs,len,rows⟩ := common (n+4)
  rw [rows] at pa pb
  have earlier (q : Table) (s : Bool) (h : q.take (n+6) = xs ++ [tip (List.replicate (n+4) 0) s]) :
      q.take (n+5) = xs := by
    have eq := congrArg (List.take (n+5)) h
    rw [List.take_take,Nat.min_eq_left (by omega : n+5 ≤ n+6)] at eq
    simpa [← len] using eq
  refine ⟨t,rays,built,got,four,a,ma,b,mb,aid,bid,(earlier _ _ pa).trans (earlier _ _ pb).symm,
    fun same => pa.trans (same ▸ pb.symm),?_⟩
  intro different
  have sign : compareTable ((mapCanonicalAtomicLayers a.key.rule1a).take (n+6))
      ((mapCanonicalAtomicLayers b.key.rule1a).take (n+6)) = (if once then .gt else .lt) := by
    rw [pa,pb,skip_rows]
    cases s <;> cases once <;> simp_all [compareTable,compareSparseCanonicalLayers,List.compareLex_cons_cons,tip_order]
  have full : compareTable (mapCanonicalAtomicLayers a.key.rule1a) (mapCanonicalAtomicLayers b.key.rule1a) =
      (if once then .gt else .lt) := by
    apply Eq.trans _ sign
    apply strict_take
    change compareTable _ _ ≠ .eq
    rw [sign]; cases once <;> decide
  rw [compare_projection] at full
  exact ⟨sign,full,by cases once <;> simp_all [donorRayBefore]⟩

end PartnerSignedCopyDecision
assert_kernel_only PartnerSignedCopyDecision.molecular_prefix
assert_kernel_only PartnerSignedCopyDecision.copy_decision
