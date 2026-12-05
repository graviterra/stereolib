import PartnerHalogenSpheres
import TetraStereo.OneCenter.LocalizedRootwardConstitutionalSeparation

/-! From a physical occurrence at a specified depth to an actual entry
of the sorted constitutional component key at that same depth. -/
namespace PartnerHalogenEntries
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid
open PartnerCutSpheres PartnerHalogenSpheres PartnerRingTopology PartnerDonorBranches PartnerTetherForks
open private source children comparisonRoot? cut component? remoteDistance from TetraStereo.Engine.RingAlkeneAuxiliary
open private readSide from PartnerComponentTotal
open private input_read from TetraStereo.Engine.RingRawForkExchange
open private follow_reach from TetraStereo.Engine.RingInteriorCarbonRanks
open private bound from PartnerRingTopology
open private donorPath from PartnerHalogenSpheres
open private foldl_max_of_mem from TetraStereo.OneCenter.LocalizedRootwardConstitutionalSeparation

private theorem merge_hit {α : Type} {ks : List CanonicalBranchKey} {k slot}
    (located : ks[slot]? = some k) (col : CanonicalBranchKey → List (List (List Nat × α)))
    {d addr value} (hit : (addr,value) ∈ (col k).getD d []) :
    (slot::addr,value) ∈ ((List.range (canonicalChildLayerCount ks col)).map (fun j =>
      ks.zipIdx.flatMap fun e => ((col e.1).getD j []).map fun x => (e.2::x.1,x.2))).getD d [] := by
  have small : d < (col k).length := by
    by_contra! ge
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none ge] at hit
  have span := foldl_max_of_mem (fun k => (col k).length) ks 0 k (List.mem_of_getElem? located)
  have h : d < canonicalChildLayerCount ks col := lt_of_lt_of_le small span
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,h,Option.map_some,
    Option.getD_some]
  exact List.mem_flatMap.mpr ⟨(k,slot),List.mk_mem_zipIdx_iff_getElem?.mpr located,
    List.mem_map.mpr ⟨_,hit,rfl⟩⟩

/-- The two columns carry the same sorted sibling address for the
physical occurrence and its authoritative Rule 1a label. -/
theorem entry_of_depth {m : RawMolecule} {fuel depth back t k} (read : readSide m fuel depth back t = some k)
    {d p} (atDepth : AtDepth t d p) :
    ∃ addr label, addr.length = d ∧ m.canonicalRule1aLabelAuthoritative? p = some label ∧
      (addr,p) ∈ k.constitutional.sourceNodes.getD d [] ∧ (addr,label) ∈ k.constitutional.rule1a.getD d [] := by
  induction atDepth generalizing fuel depth back k with
  | here t =>
    cases fuel with
    | zero => contradiction
    | succ f =>
      obtain ⟨ks,_,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨r,built,returned⟩ := Option.bind_eq_some_iff.mp rest
      cases returned
      unfold canonicalRootKeyAuthoritativeWithRule1b? at built
      obtain ⟨z,hz,rest⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp rest
      cases out
      exact ⟨[],z,rfl,hz,List.mem_cons_self,List.mem_cons_self⟩
  | @down t u d p mem deep ih =>
    cases fuel with
    | zero => contradiction
    | succ f =>
      obtain ⟨ks,reads,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨r,built,returned⟩ := Option.bind_eq_some_iff.mp rest
      cases returned
      obtain ⟨child,hc,ok⟩ := input_read reads mem
      obtain ⟨path,z,len,hz,hs,ha⟩ := ih (show readSide m f (depth+1) (cut t u (some back)) u = some child from ok)
      let sorted := (sortCanonicalRule3Keys ks).map (·.constitutional)
      have cm : child.constitutional ∈ sorted := List.mem_map.mpr ⟨_,(sortCanonicalRule3Keys_perm _).mem_iff.mpr hc,rfl⟩
      obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp cm
      have sh := merge_hit slot (·.sourceNodes) hs
      have ah := merge_hit slot (·.rule1a) ha
      unfold canonicalRootKeyAuthoritativeWithRule1b? at built
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp rest
      cases out
      exact ⟨i::path,z,by simp [len],hz,sh,ah⟩

/-- Actual sorted constitutional columns of the incoming and tether keys,
at the production fuel and depth, for all lengths and all copy projections. -/
theorem paired_entries (n : Nat) (once high right : Bool) (core policy : Nat → Nat → Bool) :
    let m := molecularGraph n once high
    let d := 2*n+7
    ∃ t, comparisonRoot? m 0 = some t ∧
      ∃ (donor : Cursor) (back out : CanonicalSourceTree) (ka kb : CanonicalRule3Key)
        (a b : CanonicalBranchNode) (pa pb : List Nat),
      let v := RingCoreCopies.project core policy t
      RingTwoSidedDonors.follow? (donorPath n right) ⟨v,none⟩ = some donor ∧
      donor.back = some back ∧ (source back).atom = incoming n right ∧
      out ∈ children donor.tree ∧ (source out).atom = tether n ∧
      readSide m (2*m.atomCount+3) 1 v back = some ka ∧ readSide m (2*m.atomCount+3) 1 v out = some kb ∧
      pa.length = d ∧ pb.length = d ∧ a.provenance = .realAtom ∧ b.provenance = .realAtom ∧
      a.atom = alkeneArm n+(n+1) ∧ b.atom = haloArm n+(n+1) ∧
      (pa,a) ∈ ka.constitutional.sourceNodes.getD d [] ∧ (pb,b) ∈ kb.constitutional.sourceNodes.getD d [] ∧
      (pa,⟨if high then 35 else 9,1⟩) ∈ ka.constitutional.rule1a.getD d [] ∧
      (pb,⟨17,1⟩) ∈ kb.constitutional.rule1a.getD d [] := by
  intro m d
  obtain ⟨t,built⟩ := PartnerRootTotal.comparison_root n once high 0 (bound ..)
  let v := RingCoreCopies.project core policy t
  obtain ⟨c,back,out,a,b,run,prev,parentID,mem,outID,left,rightDepth,ar,br,aid,bid,az,bz⟩ :=
    paired_sphere n once high right built core policy
  have route := follow_reach _ run
  have total (s : CanonicalSourceTree) (hm : s ∈ c.sides) := PartnerComponentTotal.projected_side_total
    (PartnerRootTotal.admitted n once high).1 (PartnerRootTotal.supported n once high) (bound ..) built core policy route hm 1 v
  obtain ⟨ka,readA⟩ := total back (by simp [Cursor.sides,prev])
  obtain ⟨kb,readB⟩ := total out (List.mem_append_right _ mem)
  obtain ⟨pa,x,lena,xa,sa,ha⟩ := entry_of_depth readA left
  obtain ⟨pb,y,lenb,yb,sb,hb⟩ := entry_of_depth readB rightDepth
  simp [canonicalRule1aLabelAuthoritative?,ar,az] at xa
  simp [canonicalRule1aLabelAuthoritative?,br,bz] at yb
  exact ⟨t,built,c,back,out,ka,kb,a,b,pa,pb,run,prev,parentID,mem,outID,readA,readB,
    lena,lenb,ar,br,aid,bid,sa,sb,xa ▸ ha,yb ▸ hb⟩

end PartnerHalogenEntries
assert_kernel_only PartnerHalogenEntries.entry_of_depth
assert_kernel_only PartnerHalogenEntries.paired_entries
