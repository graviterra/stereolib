import PartnerSignedCopyDecision

/-! Physical labels and child budgets on both carbon chains at both partner forks. -/
namespace PartnerPendantInventory
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid
open PartnerDepth.Molecules PartnerRingTopology PartnerHydrogenInventory PartnerTetherForks PartnerHalogenSpheres
open PartnerProjectedPaths PartnerMethyleneWalk
open AuthoritativeCIPMoleculeCursorRanking AuthoritativeCIPCursorSupport
open private source children from TetraStereo.Engine.RingAlkeneAuxiliary
open private Block.counts endBlocks used_formula from PartnerHydrogenInventory
open private total_after_expansion from PartnerDonorBranches
open private canonicalCopiesForBond flatMap_canonicalCopies_length_le incidentBondOrderSum_eq_sum
  eraseCanonicalParentCopy_length_lt_of_mem child_parent_copy_mem_rawCopies
  from TetraStereo.OneCenter.CIPAuthoritativeValenceBondingNumber

def base (n : Nat) (remote : Bool) := if remote then haloArm n else alkeneArm n
def offset (n : Nat) (viaO : Bool) := if viaO then n+3 else 0
def count (n : Nat) (viaO : Bool) := if viaO then n+2 else n+1
def first (n : Nat) (remote viaO : Bool) := base n remote + offset n viaO
def marker (remote viaO high : Bool) := if remote then 17 else if viaO != high then 35 else 9

private def hs (n : Nat) := List.replicate (n+1) 2 ++ 0 :: 0 :: (List.replicate (n+2) 2 ++ [0])

private theorem hs_length (n : Nat) : (hs n).length = 2*n+6 := by simp [hs]; omega

private theorem schedule (n : Nat) (once high : Bool) : ∃ pre : List Nat,
    pre.length = alkeneArm n ∧ counts n once high = pre ++ hs n ++ hs n := by
  let pre := [0,0,1,0,0] ++ List.replicate (4*(n+4)+1) 2 ++ [3]
  refine ⟨pre,by simp [pre,alkeneArm]; omega,?_⟩
  simp [counts,blocks,endBlocks,Block.counts,hs,pre,List.replicate_succ (n := 1),List.append_assoc]

private theorem schedule_at (n : Nat) (once high remote : Bool) (i : Nat) (hi : i < 2*n+6) :
    (counts n once high).getD (base n remote+i) 0 = (hs n).getD i 0 := by
  obtain ⟨pre,len,eq⟩ := schedule n once high
  rw [eq]
  have start : haloArm n = alkeneArm n + (hs n).length := by rw [hs_length]; rfl
  have bound : i < (hs n).length := (hs_length n).symm ▸ hi
  cases remote <;> simp only [base,Bool.false_eq_true,if_false,if_true,start,← len,List.getD_eq_getElem?_getD,
    List.append_assoc,List.getElem?_append_right (by omega : pre.length ≤ pre.length+i),
    List.getElem?_append_right (by omega : pre.length ≤ pre.length+(hs n).length+i),Nat.add_sub_cancel_left,
    List.getElem?_append_left bound,show pre.length+(hs n).length+i-pre.length = (hs n).length+i by omega,
    List.getElem?_append_right (Nat.le_add_right _ _)]

private theorem elements_at (n : Nat) (once high remote : Bool) (i : Nat) (hi : i < 2*n+6) :
    (molecularGraph n once high).atomZAt (base n remote+i) =
      (labels n (marker remote false high) (marker remote true high)).getD i 0 := by
  have parts := arm_elements n once high
  have eq : (List.range' (base n remote) (2*n+6)).map (molecularGraph n once high).atomZAt =
      labels n (marker remote false high) (marker remote true high) := by
    cases remote <;> cases high <;> first | exact parts.1 | exact parts.2
  have e := congrArg (fun xs : List Nat => xs.getD i 0) eq
  simpa [List.getD_eq_getElem?_getD,List.getElem?_range',hi] using e

def MethyleneAt (n : Nat) (once high : Bool) (i : Nat) := 0 < i ∧ i < 8*n+35 ∧
  (molecularGraph n once high).atomZAt i = 6 ∧ (counts n once high).getD i 0 = 2

theorem carbon_run (n : Nat) (once high remote viaO : Bool) (j : Nat) (inRun : j < count n viaO) :
    MethyleneAt n once high (first n remote viaO+j) := by
  let i := offset n viaO+j
  have bound : i < 2*n+6 := by cases viaO <;> simp_all [i,offset,count] <;> omega
  have z := elements_at n once high remote i bound
  have h := schedule_at n once high remote i bound
  have pos : 0 < first n remote viaO+j := by cases remote <;> simp [first,base,alkeneArm,haloArm]
  have old : first n remote viaO+j < 8*n+35 := by
    cases remote <;> cases viaO <;> simp [count] at inRun <;> simp [first,base,offset,haloArm,alkeneArm] <;> omega
  refine ⟨pos,old,?_,?_⟩
  all_goals rw [first,Nat.add_assoc]
  · rw [z]
    cases viaO <;> simp [count] at inRun <;> simp [i,offset,labels,List.getD_eq_getElem?_getD,
      List.getElem?_append_left,inRun]
    grind
  · rw [h]
    cases viaO <;> simp [count] at inRun <;> simp [i,offset,hs,List.getD_eq_getElem?_getD,
      List.getElem?_append_left,inRun]
    grind

theorem tip_data (n : Nat) (once high remote viaO : Bool) :
    let v := first n remote viaO + count n viaO
    0 < v ∧ v < 8*n+35 ∧ (molecularGraph n once high).atomZAt v = marker remote viaO high ∧
      (counts n once high).getD v 0 = 0 ∧ writtenValence n once v = 1 := by
  intro v
  let i := offset n viaO+count n viaO
  have bound : i < 2*n+6 := by cases viaO <;> simp [i,offset,count] <;> omega
  have eq : v = base n remote+i := by simp [v,i,first,Nat.add_assoc]
  have z := elements_at n once high remote i bound
  have h := schedule_at n once high remote i bound
  rw [eq,z,h]
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases remote <;> simp [base,alkeneArm,haloArm]
  · cases remote <;> cases viaO <;> simp [i,offset,count,base,alkeneArm,haloArm] <;> omega
  · cases viaO <;> simp [i,offset,count,labels,List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp; omega : (List.replicate (n+1) 6).length ≤ n+3+(n+2)),
      show n+3+(n+2)-(n+1) = (n+2)+2 by omega]
  · cases viaO <;> simp [i,offset,count,hs,List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp; omega : (List.replicate (n+1) 2).length ≤ n+3+(n+2)),
      show n+3+(n+2)-(n+1) = (n+2)+2 by omega]
  · cases remote <;> cases viaO <;> simp [i,offset,count,base,alkeneArm,haloArm,writtenValence] <;>
      split_ifs <;> omega

private theorem outdegree {m : RawMolecule} (admit : m.Admissible) {par q} (g : CanonicalCenterTreeNode m 0 par)
    (member : q ∈ m.canonicalChildren par) : (m.canonicalChildren q).length < m.incidentBondOrderSum q.atom := by
  have size := (flatMap_canonicalCopies_length_le m q (CanonicalCenterTreeNode.child g member).history_head
    admit.1 admit.2 m.bonds (fun _ h => h)).trans_eq (incidentBondOrderSum_eq_sum m q.atom).symm
  have erased := eraseCanonicalParentCopy_length_lt_of_mem q.parent _ (child_parent_copy_mem_rawCopies admit.1 admit.2 member)
  have less : (m.canonicalChildCopies q).length < (m.bonds.flatMap (canonicalCopiesForBond m q)).length := erased
  unfold canonicalChildren
  split <;> simp only [List.length_nil,List.length_map] <;> omega

theorem child_budget {n once high t} (r : Ready n once high t) (pos : 0 < (source t).atom)
    (old : (source t).atom < 8*n+35) :
    (children t).length < writtenValence n once (source t).atom + (counts n once high).getD (source t).atom 0 := by
  let m := molecularGraph n once high
  let raw := skeleton n once high
  let v := (source t).atom
  have oldBound : v < raw.atomCount := by rwa [show raw.atomCount = _ from (heavy_counts n once high).1]
  have eq := congrArg (fun xs : List Nat => xs.getD v 0) (all_counts n once high)
  have h : raw.hydrogenCountAt v = (counts n once high).getD v 0 := by
    simpa [raw,List.getD_eq_getElem?_getD,oldBound] using eq
  have sum : m.incidentBondOrderSum v = writtenValence n once v + (counts n once high).getD v 0 := by
    change raw.withExplicitHydrogens.incidentBondOrderSum v = _
    rw [total_after_expansion raw v oldBound,h,used_formula]
  have width (q : CanonicalBranchNode) (g : CanonicalCenterTreeNode m 0 q) (nonroot : 0 < q.atom) :
      (m.canonicalChildren q).length < m.incidentBondOrderSum q.atom := by
    cases g with
    | root => contradiction
    | child gen mem => exact outdegree (PartnerRootTotal.admitted n once high) gen mem
  obtain ⟨⟨keep,_,perm⟩,_⟩ := view_layout r.view
  have len := perm.length_eq
  simp only [List.length_map] at len
  exact len ▸ (sum ▸ (lt_of_le_of_lt List.filter_sublist.length_le (width _ r.generated pos)))

end PartnerPendantInventory
assert_kernel_only PartnerPendantInventory.carbon_run
assert_kernel_only PartnerPendantInventory.tip_data
assert_kernel_only PartnerPendantInventory.child_budget
