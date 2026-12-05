import PartnerArmLayerTie
import TetraStereo.UniversalProof.HydrogenWrittenNeighborRecoveryProofs.HydrogenWrittenNeighborRecovery

/-! Follow the near-end compiler from its written exterior order through the
two ties and the addressed shared-donor test to its final tetrahedral sorts. -/
namespace PartnerNearPlan
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary
open PartnerRingTopology PartnerDepth.Molecules PartnerDonorBranches PartnerArmDonorRecords PartnerFourRayOrder
open TetraStereo.UniversalProof.HydrogenWrittenNeighborRecoveryProofs.HydrogenWrittenNeighborRecovery
open private single from PartnerRingTopology
open private threshold from PartnerDonorBranches
open private root_inventory targetBonds edge policy projected from PartnerCopyForks
open private Block.counts from PartnerHydrogenInventory
open private comparisonRoot? exterior? planWithCore? EndPlan EndPlan.selection assembleEnds? orderSides tetraOrderIn?
  from TetraStereo.Engine.RingAlkeneAuxiliary
open private compile? from TetraStereo.Engine.RingMonoalkeneCopyAudit

private def adjacent (b : RawBond) : Option Nat :=
  if b.source == 0 then some b.target else if b.target == 0 then some b.source else none

private theorem segment_zero (s : Segment) (pos : 0 < s.lo) (cap : ∀ a ∈ s.cap, 0 < a) :
    s.bonds.filterMap adjacent = if s.entry = 0 then [s.lo] else [] := by
  have body : ((List.range' s.lo s.steps).map fun i => single i (i+1)).filterMap adjacent = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro e he; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have := (List.mem_range'_1.mp hi).1
    simp [single,adjacent,show i ≠ 0 by omega]
  have last : (s.cap.toList.map (single (s.lo+s.steps))).filterMap adjacent = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro e he; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    have gt := cap v (by simpa using hv)
    simp [single,adjacent,show v ≠ 0 by omega]; omega
  simp only [Segment.bonds,List.filterMap_cons,List.filterMap_append,body,last,List.append_nil]
  by_cases eq : s.entry = 0 <;> simp [single,adjacent,eq,show s.lo ≠ 0 by omega]

theorem exterior (n : Nat) (once high : Bool) :
    exterior? (molecularGraph n once high) 0 1 = some (start n false,start n true) := by
  let raw := skeleton n once high
  let m := molecularGraph n once high
  let a := start n false
  let b := start n true
  have inside : 0 < raw.atomCount := by rw [show raw.atomCount = _ from (heavy_counts n once high).1]; omega
  have before : raw.writtenNeighbors 0 = [1,a,b] := by
    change raw.bonds.filterMap adjacent = _
    rw [show raw.bonds = _ from heavy_bonds n once high]
    simp [segments,List.flatMap_cons,List.filterMap_append,adjacent,start,a,b]
    repeat' rw [segment_zero _ (by dsimp; omega) (by simp)]
    rfl
  have counts := congrArg (fun xs : List Nat => xs[0]?) (PartnerHydrogenInventory.all_counts n once high)
  have zero : raw.hydrogenCountAt 0 = 0 := by
    simpa [raw,inside,PartnerHydrogenInventory.blocks,Block.counts,List.replicate_succ] using counts
  let state := (expansionPrefix raw raw.atomCount).toRawMolecule
  have row : state.writtenNeighbors 0 = [1,a,b] := by
    rw [show state.writtenNeighbors 0 = _ from expansionPrefix_writtenNeighbors_self raw raw.atomCount 0 inside inside,
      zero,List.range_zero,List.map_nil,insertHydrogenInOrder_empty_block,before]
  have size : state.atomCount = 24*n+85 := PartnerHydrogenInventory.expanded_size n once high
  have inv : (inventory m 0).Perm [(1,2),(a,1),(b,1)] := root_inventory n once high
  have pos (v) : v ∈ [1,a,b] ↔ 0 < m.bondOrder 0 v := by
    by_cases eq : 0 = v
    · subst v; simp [a,b,start,bondOrder]; omega
    rw [threshold m 0 v 0 eq]
    simp only [inv.mem_iff,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨2,by simp⟩
      · exact ⟨1,by simp⟩
      · exact ⟨1,by simp⟩
    · rintro ⟨j,h,_⟩; tauto
  have norm := exactWrittenNeighbors_eq_of_local state 0 (by rw [row]; simp [a,b,start]; omega)
    (by intro v hv; rw [row] at hv; simp [a,b,start] at hv; omega)
    (by intro v; rw [row]; exact pos v)
  have normAt := withExactWrittenNeighbors_writtenNeighbors state ⟨0,by change 0 < state.atomCount; omega⟩
  change m.writtenNeighbors 0 = state.exactWrittenNeighbors 0 at normAt
  change exterior? m 0 1 = _
  simp [exterior?,normAt,norm,row,a,b]

/-- With both constitutional and Rule 3 ties discharged, the whole target
bond plan follows from the two internal sorts on the actual donor nodes.
The coordinate map is only used after plan compilation. -/
theorem compiled_of_orders (n : Nat) (once high s : Bool) {root x y}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some root)
    (left : tetraOrderIn? (molecularGraph n once high) (projected s root) (donorNode n false) = some x)
    (right : tetraOrderIn? (molecularGraph n once high) (projected s root) (donorNode n true) = some y) :
    compile? (molecularGraph n once high) 0 1 s = some (.shared ⟨PartnerBondFrame.axis n,2,n+5,x,y⟩) := by
  let m := molecularGraph n once high
  obtain ⟨r,ls,hr,rows⟩ := PartnerArmLayerTie.equal_layers n once high
  rw [built] at hr; cases hr
  have depth (side : Bool) : (donorNode n side).depth = n+5 := by simp [donorNode,CanonicalBranchNode.depth,arm]
  have near : planWithCore? m (fun _ _ _ => some none) (projected s) 0 1 =
      some (EndPlan.shared (start n false) (start n true) 2 (n+5) x y) := by
    dsimp only [m]
    simp only [planWithCore?,exterior n once high,PartnerConstitutionalTie.tie n once high,orderSides,
      built,rows false,rows true,Option.bind_some,Option.bind_eq_bind,bne_self_eq_false,
      beq_self_eq_true,depth,Bool.and_true]
    rw [left,right]
    rfl
  have view : RingCoreCopies.project (RingCoreCopies.joins [(0,1)]) (RingCoreCopies.joins (if s then [(0,1)] else [])) =
      projected s := by cases s <;> rfl
  unfold compile?
  dsimp only
  rw [view]
  dsimp only [m] at near
  rw [near]
  simp [(PartnerBondReference.references n once high).2,EndPlan.selection,assembleEnds?,PartnerBondFrame.axis]

end PartnerNearPlan
assert_kernel_only PartnerNearPlan.exterior
assert_kernel_only PartnerNearPlan.compiled_of_orders
