import PartnerCompiledOrder

/-! The saved coordinates realize the complete copy-policy comparison at every length. -/
namespace PartnerCoordinateWitness
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary
open LocalizedGenericMarkedRecalculation PartnerRingTopology PartnerDepth.Molecules PartnerDonorBranches
open PartnerFourRayOrder PartnerPendantPaths PartnerPendantInventory PartnerHalogenSpheres
open private geom from PartnerDepth
open private neighbors from PartnerDonorHalogens
open private base_carbon from PartnerCopyForks
open private compile? from TetraStereo.Engine.RingMonoalkeneCopyAudit
open private side? from TetraStereo.Engine.RingMonoalkeneReport

def coordinates (n : Nat) (once high : Bool) : Geometry :=
  fun i => (geom (molecularGraph n once high) n).positions[i]?

private theorem donor_hydrogen (n : Nat) (once high : Bool) :
    let m := molecularGraph n once high
    (m.writtenNeighbors 2).find? (fun i => m.atomZAt i == 1) = some (8*n+35) := by
  intro m
  let h := 8*n+35
  have perm := (neighbors n once high false).1
  have hm : h ∈ m.writtenNeighbors 2 := perm.mem_iff.mpr (by simp [h,donorSites])
  have lookup := RawExpandedIntakeConstruction.atomAt?_eq_hydrogen_of_atomCount_le (skeleton n once high) h
    (by rw [(heavy_counts n once high).1]) (by change h < m.atomCount; rw [show m.atomCount = _ from PartnerHydrogenInventory.expanded_size ..]; dsimp [h]; omega)
  have hz : m.atomZAt h = 1 := by
    change (skeleton n once high).withExplicitHydrogens.atomZAt h = 1
    simp [atomZAt,lookup,AtomSpec.aliphatic,Element.atomicNumber]
  cases pick : (m.writtenNeighbors 2).find? (fun i => m.atomZAt i == 1) with
  | none => exact False.elim ((List.find?_eq_none.mp pick _ hm) (by simp [hz]))
  | some i =>
    have hit : m.atomZAt i = 1 := by simpa using List.find?_some pick
    have mem := perm.mem_iff.mp (List.mem_of_find?_eq_some pick)
    simp only [donorSites,List.mem_cons,List.not_mem_nil,or_false] at mem
    have exclude (lt : i < alkeneArm n) : False := by
      have z := base_carbon n once high lt
      change (molecularGraph n once high).atomZAt i = 1 at hit
      omega
    rcases mem with rfl|rfl|rfl|rfl <;> first | rfl | (exfalso; apply exclude; dsimp [incoming,start,tether,alkeneArm]; omega)

theorem same_coordinates (n : Nat) (once high : Bool) :
    coordinates n once high = coordinates n false false := by
  funext i
  simp only [coordinates,geom,PartnerHydrogenInventory.expanded_size,donor_hydrogen]

set_option maxHeartbeats 1000000 in
private theorem points (n : Nat) (once high : Bool) :
    let g := coordinates n once high
    g 0 = some ⟨0,0,0⟩ ∧ g 1 = some ⟨3,0,0⟩ ∧
    g (start n false) = some ⟨-1,1,0⟩ ∧ g (start n true) = some ⟨-1,-1,0⟩ ∧
    g (entry n false true) = some ⟨4,1,0⟩ ∧ g (alkeneArm n) = some ⟨4,-1,0⟩ ∧
    g (incoming n false) = some ⟨-4,1,0⟩ ∧ g (incoming n true) = some ⟨-4,-1,0⟩ ∧
    g (tether n) = some ⟨-6,0,1⟩ ∧ g (8*n+35) = some ⟨-6,0,-1⟩ := by
  dsimp only
  simp only [coordinates,geom,donor_hydrogen,PartnerHydrogenInventory.expanded_size,List.getElem?_map,
    incoming,start,entry,base,alkeneArm,tether,Bool.false_eq_true,↓reduceIte]
  repeat' constructor
  all_goals
    rw [List.getElem?_range (by omega)]
    simp only [Option.map_some,Option.get!_some,beq_iff_eq]
    first | rfl | simp (disch := first | decide | omega) only [if_pos,if_neg]

def run (n : Nat) (once high s : Bool) (g : Geometry) :=
  (compile? (molecularGraph n once high) 0 1 s).bind (BondPlan.outcome? g)

theorem descriptor (n : Nat) (once high s : Bool) :
    run n once high s (coordinates n once high) = some (.enantiomorphicDoubleBond
      (if incomingWins once high s then .seqTrans else .seqCis)) := by
  obtain ⟨p,q,a,b,x,y,l,r,t,h⟩ := points n once high
  have face : (PartnerBondFrame.axis n).measure (coordinates n once high) = some true := by
    unfold PartnerBondFrame.axis Frame.measure RingMonoalkeneReport.Exocyclic.cisArm? side?
    simp only [List.mapM_cons,List.mapM_nil,p,q,a,b,x,y,bind,pure,Option.bind_some]
    decide +kernel
  rw [run,PartnerCompiledOrder.readback,PartnerBondFrame.parity,PartnerDonorHand.frame]
  cases w : incomingWins once high s <;>
    simp only [atomOrder,Bool.false_eq_true,↓reduceIte,Bool.not_false,List.cons_append,List.nil_append,
      readback?,List.mapM_cons,List.mapM_nil,l,r,t,h,bind,pure,Option.bind_some,face] <;>
    decide +kernel

end PartnerCoordinateWitness
assert_kernel_only PartnerCoordinateWitness.descriptor
