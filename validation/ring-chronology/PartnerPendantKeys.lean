import PartnerPendantPaths

/-! Complete Rule 1a keys of the four physical haloalkyl chains. -/
namespace PartnerPendantKeys
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand RingDonorCentroid
open PartnerPendantPaths PartnerPendantInventory PartnerCopyCorridor PartnerLocalPrefix PartnerRingTopology
open private source children comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private atom spacer stack_perm carbon_spacer Label hydrogen skip_rows from PartnerCopyCorridor
open private stack from TetraStereo.Engine.RingRationalLigand
open private mapM_perm from TetraStereo.Engine.RingActivePairs
open private readSide from PartnerComponentTotal
open private bound from PartnerRingTopology
open private follow_reach from TetraStereo.Engine.RingInteriorCarbonRanks

abbrev Row := List (List Nat × ℚ)
def endRow (z : ℚ) : Row := [([0],z),([1],1),([2],1)]
def tailProfile : Nat → ℚ → Table
  | 0,z => [endRow z]
  | k+1,z => spacer :: (tailProfile k z).map (prefixCanonicalAtomicValueLayer 0)
def profile : Nat → ℚ → Table
  | 0,z => [atom z]
  | k+1,z => atom 6 :: tailProfile k z

theorem common_rows (k : Nat) : ∃ xs : Table, ∃ hs : Row, xs.length = k ∧ ∀ z,
    profile k z = xs ++ [((List.replicate k 0,z)::hs)] := by
  cases k with
  | zero => exact ⟨[],[],rfl,fun _ => rfl⟩
  | succ k =>
    suffices ∃ ys : Table, ∃ hs : Row, ys.length = k ∧ ∀ z,
      tailProfile k z = ys ++ [((List.replicate (k+1) 0,z)::hs)] by
      obtain ⟨ys,hs,len,shape⟩ := this
      exact ⟨atom 6 :: ys,hs,by simp [len],fun z => by simp [profile,shape]⟩
    induction k with
    | zero => exact ⟨[],[([1],1),([2],1)],rfl,fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨ys,hs,len,shape⟩ := ih
      exact ⟨spacer :: ys.map (prefixCanonicalAtomicValueLayer 0),prefixCanonicalAtomicValueLayer 0 hs,
        by simp [len],fun z => by simp [tailProfile,shape,prefixCanonicalAtomicValueLayer,List.replicate_succ]⟩

private theorem read_complete {m k t z} (path : AlkylPath m z k t)
    (halo : z = 9 ∨ z = 17 ∨ z = 35) (extra : Nat) :
    observe? m (k+(extra+1)) t = some (profile k z) := by
  obtain ⟨f,chain,mark,ends⟩ := path
  induction chain with
  | atFork =>
    cases extra <;> simp [profile,observe?,mark,ends,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator] <;> rfl
  | @spacer k t a h j f carbon layout _ hl he jl je ih =>
    let hgt := k+(extra+1)
    have triple : [a,h,j].mapM (observe? m hgt) = some [profile k z,[atom 1],[atom 1]] := by
      have main : observe? m hgt a = some (profile k z) := ih mark ends
      have H (v) (l : Label m v 1) (e : children v = []) : observe? m hgt v = some [atom 1] := by
        rw [show hgt = (k+extra)+1 by dsimp [hgt]; omega]; exact hydrogen l e _
      simp [List.mapM_cons,main,H h hl he,H j jl je]
    obtain ⟨tables,read,perm⟩ := mapM_perm layout triple
    rw [show k+1+(extra+1) = hgt+1 by omega,observe?]
    simp [carbon,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator,show hgt ≠ 0 by dsimp [hgt]; omega,read]
    rw [stack_perm perm]
    cases k with
    | zero => rcases halo with rfl|rfl|rfl <;> decide
    | succ k => exact carbon_spacer _

private theorem exact_key {m t z k fuel depth back key}
    (path : AlkylPath m z k t) (halo : z = 9 ∨ z = 17 ∨ z = 35)
    (got : readSide m fuel depth back t = some key) : table key = profile k z := by
  obtain ⟨xs,hs,len,shape⟩ := common_rows k
  have eq := Option.some.inj ((prefix_of_component got _).symm.trans (read_complete path halo 1))
  have size := congrArg List.length eq
  rw [shape] at size
  simp [len] at size
  have short : (table key).length ≤ k+(1+1) := by omega
  rwa [List.take_of_length_le short] at eq

/-- These keys are read with production fuel from actual incident components,
under every projection, also on the carbon chain reached through oxygen. -/
theorem molecular_key (n : Nat) (once high remote viaO right : Bool) {t}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some t) (core policy : Nat → Nat → Bool) :
    let m := molecularGraph n once high
    let view := RingCoreCopies.project core policy t
    ∃ c u key, RingTwoSidedDonors.follow? (approach n remote viaO right) ⟨view,none⟩ = some c ∧
      u ∈ children c.tree ∧ (source u).atom = first n remote viaO ∧
      readSide m (2*m.atomCount+3) 1 view u = some key ∧
      table key = profile (count n viaO) (marker remote viaO high) := by
  intro m view
  obtain ⟨c,u,run,mem,uid,arm⟩ := physical_arm n once high remote viaO right built core policy
  obtain ⟨key,read⟩ := PartnerComponentTotal.projected_side_total (PartnerRootTotal.admitted n once high).1
    (PartnerRootTotal.supported n once high) (bound ..) built core policy (follow_reach _ run)
    (List.mem_append_right c.back.toList mem) 1 view
  exact ⟨c,u,key,run,mem,uid,read,exact_key arm (by cases remote <;> cases high <;> cases viaO <;> decide) read⟩

/-- The competing partners' direct arms first disagree at sphere n+2 from
the first arm carbon. Beyond oxygen the reversed substitution first appears
one sphere later when measured from that arm's first carbon. -/
theorem paired_decision (n : Nat) (once high viaO right : Bool) (core policy : Nat → Nat → Bool) :
    let m := molecularGraph n once high
    let k := count n viaO
    ∃ t, comparisonRoot? m 0 = some t ∧ ∃ ca cb a b ka kb,
      let v := RingCoreCopies.project core policy t
      RingTwoSidedDonors.follow? (approach n false viaO right) ⟨v,none⟩ = some ca ∧
      RingTwoSidedDonors.follow? (approach n true viaO right) ⟨v,none⟩ = some cb ∧
      a ∈ children ca.tree ∧ (source a).atom = first n false viaO ∧
      b ∈ children cb.tree ∧ (source b).atom = first n true viaO ∧
      readSide m (2*m.atomCount+3) 1 v a = some ka ∧ readSide m (2*m.atomCount+3) 1 v b = some kb ∧
      ∃ same hs, same.length = k ∧
        table ka = same ++ [(List.replicate k 0,(marker false viaO high : ℚ))::hs] ∧
        table kb = same ++ [(List.replicate k 0,17)::hs] ∧
        compareSparseCanonicalLayers compareCIPAtomicLabel ka.constitutional.rule1a kb.constitutional.rule1a =
          (if viaO != high then .gt else .lt) := by
  intro m k
  obtain ⟨t,built⟩ := PartnerRootTotal.comparison_root n once high 0 (bound ..)
  obtain ⟨ca,a,ka,wa,ma,aid,ra,pa⟩ := molecular_key n once high false viaO right built core policy
  obtain ⟨cb,b,kb,wb,mb,bid,rb,pb⟩ := molecular_key n once high true viaO right built core policy
  obtain ⟨xs,hs,len,shape⟩ := common_rows k
  rw [shape] at pa pb
  refine ⟨t,built,ca,cb,a,b,ka,kb,wa,wb,ma,aid,mb,bid,ra,rb,xs,hs,len,pa,pb,?_⟩
  change compareSparseCanonicalLayers compareCIPAtomicLabel _ _ = _
  rw [← compare_projection]
  change compareTable (table ka) (table kb) = _
  rw [pa,pb,skip_rows]
  cases viaO <;> cases high <;> simp [marker,compareTable,compareSparseCanonicalLayers,compareSparseCanonicalLayer,
    List.compareLex_cons_cons,compareSparseCanonicalEntry_samePath,show compareRule1aValue 9 17 = .lt by decide,
    show compareRule1aValue 35 17 = .gt by decide]

end PartnerPendantKeys
assert_kernel_only PartnerPendantKeys.paired_decision
