import PartnerProjectedForks

/-! Exact first Rule 1a decision at the two physical partner cuts. -/
namespace PartnerMolecularForkDecision
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid RingRationalLigand
open PartnerRingTopology PartnerProjectedPaths PartnerTetherForks PartnerHalogenSpheres PartnerPendantPaths
open PartnerPendantInventory PartnerTargetBranches PartnerPhysicalArms PartnerPhysicalFork PartnerProjectedForks
open PartnerPendantKeys PartnerLocalPrefix PartnerSortedContexts
open private source children comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private edge policy projected from PartnerCopyForks
open private bound from PartnerRingTopology
open private duplicate from PartnerTetherForks
open private core_carbon from PartnerForkLabels
open private stack from TetraStereo.Engine.RingRationalLigand
open private readSide from PartnerComponentTotal
open private select from PartnerMethyleneWalk
open private follow_append from TetraStereo.Engine.RingRawForkExchange
open private follow_reach from TetraStereo.Engine.RingInteriorCarbonRanks

def copies (suppressed : Bool) : List Table := if suppressed then [] else [[[([],6)]]]

private theorem carbon_copy {n once high d} (view : View (molecularGraph n once high) d)
    {p b} (src : source d = duplicate p b) (small : b < 5) :
    Realizes (molecularGraph n once high) d [[([],6)]] := by
  obtain ⟨⟨keep,_,arr⟩,_⟩ := view_layout view
  rw [src] at arr
  have empty : children d = [] := by
    have e : ((molecularGraph n once high).canonicalChildren (duplicate p b)) = [] := rfl
    rw [e,List.filter_nil] at arr
    simpa using arr.eq_nil
  have z := core_carbon n once high b small
  have lab := PartnerForkLabels.multiple_label n once high (duplicate p b) p.depth rfl
  change _ = some (⟨(molecularGraph n once high).atomZAt b,1⟩ : CIPAtomicLabel) at lab
  rw [z] at lab
  change Realizes _ d (stack 6 [])
  apply assemble _ (empty ▸ List.Perm.nil) .nil
  simp [src,lab,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator]

private theorem perm_of_cover {α : Type} {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys)
    (size : ys.length = xs.length) : ys.Perm xs :=
  ((nd.subperm sub).perm_of_length_le size.le).symm

private theorem profiled {n once high right remote s t p}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some t)
    (walk : RingTwoSidedDonors.follow? (toPartner n remote right) ⟨projected s t,none⟩ = some p) :
    Realizes (molecularGraph n once high) p.tree
      (PartnerMatchedFork.fork n (marker remote false high) (marker remote true high) (copies (if remote then once else s))) := by
  obtain ⟨q,a,o,run,arms⟩ := actual n once high remote right built edge (policy s)
  have eq : some p = some q := walk.symm.trans run
  cases eq
  obtain ⟨pid,view,inv⟩ := PartnerProjectedForks.inventory n once high s right remote built walk
  let b := backAtom remote
  let v := partnerNode n remote right
  let sup := if remote then once else s
  have shape : ((children p.tree).map source).Perm (nodes n v b remote sup) := inv
  have small : b < 5 := by cases remote <;> decide
  have label : ((molecularGraph n once high).canonicalRule1aLabelAuthoritative? (source p.tree)).map canonicalLabelValue = some 6 := by
    have real : (partnerNode n remote right).provenance = .realAtom := by cases remote <;> rfl
    have z := core_carbon n once high (partnerNode n remote right).atom (by cases remote <;> first | exact (show 1 < 5 by decide) | exact (show 4 < 5 by decide))
    simp [pid,canonicalRule1aLabelAuthoritative?,real,z,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator]
  have diff : first n remote false < entry n remote true := by simp [entry,first,offset]
  have above : b < first n remote false := by cases remote <;> simp [b,backAtom,first,base,offset,alkeneArm,haloArm]
  have ao : a ≠ o := by intro e; have := arms.carbon_id; rw [e,arms.oxygen_id] at this; omega
  have len := shape.length_eq
  change Realizes _ _ (PartnerMatchedFork.fork n _ _ (copies sup))
  cases hs : sup with
  | true =>
    rw [hs] at len
    have perm : (children p.tree).Perm [a,o] := perm_of_cover (by simp [ao])
      (by simpa using And.intro arms.carbon_mem arms.oxygen_mem) (by simpa [nodes] using len)
    exact assemble label perm (.cons arms.carbon_key (.cons arms.oxygen_key .nil))
  | false =>
    rw [hs] at shape len
    obtain ⟨d,mem,src⟩ := List.mem_map.mp (shape.mem_iff.mpr (show duplicate v b ∈ nodes n v b remote false from List.mem_cons_self))
    have id : (source d).atom = b := src ▸ rfl
    have ad : a ≠ d := by intro e; have := arms.carbon_id; rw [e,id] at this; omega
    have od : o ≠ d := by intro e; have := arms.oxygen_id; rw [e,id] at this; omega
    have perm : (children p.tree).Perm [a,o,d] := perm_of_cover (by simp [ao,ad,od])
      (by simpa using And.intro arms.carbon_mem (And.intro arms.oxygen_mem mem)) (by simpa [nodes] using len)
    exact assemble label perm (.cons arms.carbon_key (.cons arms.oxygen_key (.cons (carbon_copy ((view_layout view).2 d mem) src small) .nil)))

/-- The actual production component at either partner has the full assembled
key, with multiplicity determined by the local bond and selected projection. -/
theorem partner_key (n : Nat) (once high right remote s : Bool) {t}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some t) :
    let m := molecularGraph n once high
    let v := projected s t
    ∃ p k, RingTwoSidedDonors.follow? (toPartner n remote right) ⟨v,none⟩ = some p ∧
      readSide m (2*m.atomCount+3) 1 v p.tree = some k ∧
      table k = PartnerMatchedFork.fork n (marker remote false high) (marker remote true high) (copies (if remote then once else s)) := by
  intro m v
  obtain ⟨p,_,_,run,_⟩ := actual n once high remote right built edge (policy s)
  have forms := profiled built run
  have splitPath : toPartner n remote right = (if remote then itinerary n right else []) ++ [if remote then 4 else 1] := by cases remote <;> rfl
  have steps := run
  rw [splitPath,follow_append] at steps
  obtain ⟨prev,wp,step⟩ := Option.bind_eq_some_iff.mp steps
  obtain ⟨u,member,_,_,dest⟩ := select step
  have same : prev.enter u = p := Option.some.inj dest
  subst p
  obtain ⟨k,read⟩ := PartnerComponentTotal.projected_side_total (PartnerRootTotal.admitted n once high).1
    (PartnerRootTotal.supported n once high) (bound ..) built edge (policy s) (follow_reach _ wp)
    (List.mem_append_right prev.back.toList member) 1 v
  exact ⟨_,k,run,read,unique (of_key read) forms⟩

/-- Under matched treatment, the first difference between the two complete
molecular partner keys is at sphere n+3, counting the partner as sphere one. -/
theorem matched (n : Nat) (once high right : Bool) :
    let m := molecularGraph n once high
    ∃ t, comparisonRoot? m 0 = some t ∧ ∃ p q a b,
      let v := projected once t
      RingTwoSidedDonors.follow? (toPartner n false right) ⟨v,none⟩ = some p ∧
      RingTwoSidedDonors.follow? (toPartner n true right) ⟨v,none⟩ = some q ∧
      readSide m (2*m.atomCount+3) 1 v p.tree = some a ∧ readSide m (2*m.atomCount+3) 1 v q.tree = some b ∧
      (if high then FirstGreater 35 (n+2) (table a) (table b) else FirstGreater 17 (n+2) (table b) (table a)) := by
  intro m
  obtain ⟨t,built⟩ := PartnerRootTotal.comparison_root n once high 0 (bound ..)
  obtain ⟨p,a,wp,ra,pa⟩ := partner_key n once high right false once built
  obtain ⟨q,b,wq,rb,pb⟩ := partner_key n once high right true once built
  refine ⟨t,built,p,q,a,b,wp,wq,ra,rb,?_⟩
  rw [pa,pb]
  have h := PartnerMatchedFork.halogen_placements n (copies once)
  cases high <;> first | exact h.1 | exact h.2

end PartnerMolecularForkDecision
assert_kernel_only PartnerMolecularForkDecision.partner_key
assert_kernel_only PartnerMolecularForkDecision.matched
