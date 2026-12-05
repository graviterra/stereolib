import PartnerDonorHand
import TetraStereo.Examples.CumuleneRingEndRank

/-! Complete far-end reference selection in the shared-donor ring family. -/
namespace PartnerBondReference
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open PartnerRingTopology PartnerHalogenSpheres PartnerPendantInventory PartnerPendantPaths PartnerDonorBranches
open AuthoritativeCIPMoleculeCursorRanking AuthoritativeCIPCursorSupport
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)
open private compiled_first first_wins from TetraStereo.Examples.CumuleneRingEndRank
open private inventory_at_one bonds from PartnerTargetBranches
open private threshold from PartnerDonorBranches
open private oxygen_data from PartnerPhysicalArms
open RingAlkeneAuxiliary
open private exterior? constitution? orderSides planWithCore? EdgeReader EndPlan from TetraStereo.Engine.RingAlkeneAuxiliary

private theorem ligand_key (n : Nat) (once high : Bool) (p a : Nat)
    (inside : p < (molecularGraph n once high).atomCount)
    (bond : 0 < (molecularGraph n once high).bondOrder p a) :
    let m := molecularGraph n once high
    ∃ k, RingMonoalkeneReport.key? m p a = some k ∧
      ∃ tail, k.rule1a = [([],⟨m.atomZAt a,1⟩)] :: tail := by
  intro m
  have ne : a ≠ p := by rintro rfl; simp [bondOrder] at bond
  have mem := AuthoritativeCIPRule6Scheduler.canonicalRoot_mem_canonicalChildren_of_bondOrder_pos _ p a ne bond
  have width : CanonicalCenterBondingNumberSix m p := by
    intro q hq
    have bound := PartnerRootTotal.children_bound n once high inside q hq
    change (m.canonicalChildren q).length ≤ 4 at bound
    cases canonicalOriginalParent? q <;> simp <;> omega
  obtain ⟨k,built,done⟩ := RingArmPathDomain.complete_descendant inside (PartnerRootTotal.admitted n once high).1
    width (PartnerRootTotal.supported n once high) representedRule1bObservation
    (fun _ g => RingArmPathDomain.represented_total g) (m.atomCount+1) ⟨_,.root,mem⟩ (by dsimp [m]; omega)
  change m.buildCanonicalBranchKeyAuthoritativeWithRule1b _ _ _ = some k at built
  exact ⟨k,by simp [RingMonoalkeneReport.key?,built,done],compiled_first _ _ _ _ _ _ built⟩

/-- Independently recover both exterior ligands from the bond inventory, and
use the first rows of the *complete* constitutional keys to rank them. -/
theorem references (n : Nat) (once high : Bool) :
    let m := molecularGraph n once high
    let o := entry n false true
    let c := alkeneArm n
    RingMonoalkeneReport.Exocyclic.strictReferences? m 1 0 = some (o,c) ∧
      ∀ (edge : EdgeReader) project, planWithCore? m edge project 1 0 = some (EndPlan.ranked o c) := by
  intro m o c
  have size : m.atomCount = 24*n+85 := PartnerHydrogenInventory.expanded_size ..
  have inv : (inventory m 1).Perm [(0,2),(c,1),(o,1)] := inventory_at_one ..
  have distinct : 1 < c ∧ c < o ∧ o < m.atomCount := by
    dsimp [c,o,entry,base,alkeneArm]; omega
  have exactN := WrittenNeighborExact.at m (withExplicitHydrogens_writtenNeighborExact _) ⟨1,by omega⟩
  have pos (a : Nat) : 0 < m.bondOrder 1 a ↔ a ∈ [0,c,o] := by
    by_cases same : 1 = a
    · subst a; simp [bondOrder]; omega
    rw [threshold m 1 a 0 same]
    simp only [inv.mem_iff,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    constructor
    · rintro ⟨k,h,_⟩; tauto
    · rintro (rfl|rfl|rfl)
      · exact ⟨2,by simp⟩
      · exact ⟨1,by simp⟩
      · exact ⟨1,by simp⟩
  have perm : (m.writtenNeighbors 1).Perm [0,c,o] := by
    apply (List.perm_ext_iff_of_nodup exactN.1 (by simp; omega)).mpr
    intro a
    constructor
    · intro ha; exact (pos a).mp ((exactN.2.2 ⟨a,exactN.2.1 _ ha⟩).mp ha)
    · intro ha
      exact (exactN.2.2 ⟨a,by simp only [List.mem_cons,List.not_mem_nil,or_false] at ha; omega⟩).mpr ((pos a).mpr ha)
  have erased : ((m.writtenNeighbors 1).erase 0).Perm [c,o] := perm.erase 0
  have pair := List.mem_permutations'.mpr erased
  change (m.writtenNeighbors 1).erase 0 ∈ [[c,o],[o,c]] at pair
  obtain ⟨ko,ok,orow⟩ := ligand_key n once high 1 o (by change 1 < m.atomCount; omega) ((pos o).mpr (by simp))
  obtain ⟨kc,ck,crow⟩ := ligand_key n once high 1 c (by change 1 < m.atomCount; omega) ((pos c).mpr (by simp))
  change RingMonoalkeneReport.key? m 1 o = some ko at ok
  change RingMonoalkeneReport.key? m 1 c = some kc at ck
  have oz : m.atomZAt o = 8 := (oxygen_data n once high false).2.2.1
  have cz : m.atomZAt c = 6 := (carbon_run n once high false false 0 (by simp [count])).2.2.1
  have gt := first_wins ko kc _ _ (show m.atomZAt c < m.atomZAt o by omega) orow crow
  letI := TetraStereo.Examples.CanonicalBranchNaturality.compareCanonicalBranchKeys_transCmp
  have lt : compareCanonicalBranchKeys kc ko = .lt := by
    rw [Std.OrientedCmp.eq_swap (cmp := compareCanonicalBranchKeys) (a := kc) (b := ko),gt]; rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pair
  rcases pair with h|h <;>
    simp [RingMonoalkeneReport.Exocyclic.strictReferences?,h,ok,ck,gt,lt,planWithCore?,exterior?,constitution?,orderSides]

end PartnerBondReference
assert_kernel_only PartnerBondReference.references
