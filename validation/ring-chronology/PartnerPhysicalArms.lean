import PartnerPhysicalFork

/-! The two complete heavy arms incident to either real comparison partner. -/
namespace PartnerPhysicalArms
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid RingRationalLigand
open PartnerHalogenSpheres PartnerRingTopology PartnerDepth.Molecules PartnerTetherForks PartnerHydrogenInventory PartnerDonorBranches
open PartnerPendantInventory PartnerPendantPaths PartnerPendantKeys PartnerMethyleneWalk PartnerPhysicalFork
open private hs schedule_at elements_at from PartnerPendantInventory
open private source children comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private stack from TetraStereo.Engine.RingRationalLigand
open private valid_root from PartnerProjectedPaths
open private ready_walk from PartnerPendantPaths
open private select from PartnerMethyleneWalk
open private follow_append from TetraStereo.Engine.RingRawForkExchange
open private bound from PartnerRingTopology
open private readSide from PartnerComponentTotal

private theorem oxygen_data (n : Nat) (once high remote : Bool) :
    let o := entry n remote true
    0 < o ∧ o < 8*n+35 ∧ (molecularGraph n once high).atomZAt o = 8 ∧
    (counts n once high).getD o 0 = 0 ∧ writtenValence n once o = 2 := by
  change 0 < base n remote+(n+2) ∧ _
  simp only [entry,if_true]
  rw [elements_at n once high remote (n+2) (by omega),schedule_at n once high remote (n+2) (by omega)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · omega
  · cases remote <;> simp [base,alkeneArm,haloArm] <;> omega
  · simp [labels,List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp : (List.replicate (n+1) 6).length ≤ n+2),show n+2-(n+1)=1 by omega]
  · simp [hs,List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp : (List.replicate (n+1) 2).length ≤ n+2),show n+2-(n+1)=1 by omega]
  · cases remote <;> simp [base,alkeneArm,haloArm,writtenValence] <;> split_ifs <;> omega

structure Arms (n : Nat) (once high remote : Bool) (p : CanonicalSourceTree) (a o : CanonicalSourceTree) : Prop where
  carbon_mem : a ∈ children p
  carbon_id : (source a).atom = first n remote false
  carbon_key : Realizes (molecularGraph n once high) a (profile (n+1) (marker remote false high))
  oxygen_mem : o ∈ children p
  oxygen_id : (source o).atom = entry n remote true
  oxygen_key : Realizes (molecularGraph n once high) o (stack 8 [profile (n+2) (marker remote true high)])

/-- The oxygen has exactly one outward child on the physical tree under every
projection. Both it and the directly attached carbon realize their full keys. -/
theorem actual (n : Nat) (once high remote right : Bool) {root}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some root) (core policy : Nat → Nat → Bool) :
    ∃ p a o, RingTwoSidedDonors.follow? (toPartner n remote right)
      ⟨RingCoreCopies.project core policy root,none⟩ = some p ∧ Arms n once high remote p.tree a o := by
  let m := molecularGraph n once high
  let view := RingCoreCopies.project core policy root
  let c₀ : Cursor := ⟨view,none⟩
  obtain ⟨p,a,ka,wp,am,aid,ra,pa⟩ := molecular_key n once high remote false right built core policy
  obtain ⟨q,u,ku,wq,um,_,ru,pu⟩ := molecular_key n once high remote true right built core policy
  change RingTwoSidedDonors.follow? _ c₀ = some p at wp
  simp only [approach,Bool.false_eq_true,if_false,List.append_nil] at wp
  change RingTwoSidedDonors.follow? (approach n remote true right) c₀ = some q at wq
  have w := wq
  simp only [approach,if_true,follow_append,wp,Option.bind_some] at w
  obtain ⟨o,om,oid,_,done⟩ := select w
  have same : p.enter o = q := Option.some.inj done
  subst q
  obtain ⟨rid,valid⟩ := valid_root (PartnerRootTotal.admitted n once high).1 (bound ..) built
  have rootId : source c₀.tree = canonicalCenterRoot 0 := by cases root; exact rid
  have initial : Ready n once high c₀.tree := ⟨.projection _ _ valid,rootId ▸ .root,rootId ▸ rfl,
    by rw [rootId]; simp [canonicalCenterRoot],by rw [rootId]; simp [canonicalCenterRoot]⟩
  have old (v) (mem : v ∈ approach n remote true right) : v < 8*n+35 := by
    cases remote <;> cases right <;>
      simp [approach,toPartner,itinerary,arm,span,entry,base,start,tether,haloArm,alkeneArm,List.mem_range'_1] at mem <;> omega
  have ready : Ready n once high o := ready_walk _ initial old wq
  obtain ⟨pos,small,z,h,val⟩ := oxygen_data n once high remote
  have cap := child_budget ready (oid.symm ▸ pos) (oid.symm ▸ small)
  rw [oid,h,val] at cap
  change u ∈ children o at um
  have inv := List.perm_cons_erase um
  have len := inv.length_eq
  have empty : (children o).erase u = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
  rw [empty] at inv
  have ac := of_key ra
  have uc := of_key ru
  rw [pa] at ac
  rw [pu] at uc
  refine ⟨p,a,o,wp,am,aid,ac,om,oid,assemble ?_ inv (.cons uc .nil)⟩
  simp [canonicalRule1aLabelAuthoritative?,ready.real,oid,z,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator]
end PartnerPhysicalArms
assert_kernel_only PartnerPhysicalArms.actual
