import CappedDicationOrder

/-! Equality of the independent opening and retained-copy ring plans even
when the two donor approaches use independently selected cuts. -/
namespace CappedDicationPlan
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary
open PartnerRingTopology PartnerDonorBranches PartnerDepth.Molecules PartnerHalogenSpheres PartnerFourRayOrder
open CappedDicationGraph CappedDicationOrder
open private ringOrder? candidate? chain from DicationOpening
open private tetraOrderIn? from TetraStereo.Engine.RingAlkeneAuxiliary
open private compile? from TetraStereo.Engine.RingMonoalkeneCopyAudit
open private neighbors from PartnerDonorHalogens
open private base_carbon from PartnerCopyForks
open private opened_carbon from CappedForkRows
open private size_core from CappedBondInventory

/-- Reread an independently rooted opened molecule, then translate its
hydrogen ID back to the original molecule at the shared donor. -/
def order? (n : Nat) (high right : Bool) (j : Fin (n+3)) := do
  let closed := molecularGraph n true high
  let m := opened n high right j
  let t ← RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 2)
  let ids ← tetraOrderIn? m t (canonicalCenterRoot 2)
  let [h] := (closed.writtenNeighbors 2).filter (fun i => closed.atomZAt i == 1) | none
  return ids.map fun i => if m.atomZAt i == 1 then h else i

private theorem small_incoming (n : Nat) (r : Bool) : incoming n r < alkeneArm n := by
  cases r <;> simp [incoming,start,alkeneArm] <;> omega

private theorem small_tether (n : Nat) : tether n < alkeneArm n := by dsimp [tether,alkeneArm]; omega

private theorem hydrogen_id (n : Nat) (high : Bool) :
    let m := molecularGraph n true high
    (m.writtenNeighbors 2).filter (fun i => m.atomZAt i == 1) = [8*n+35] := by
  intro m
  have perm := ((neighbors n true high false).1).filter (fun i => m.atomZAt i == 1)
  have arms (r) : m.atomZAt (incoming n r) = 6 := base_carbon n true high (small_incoming n r)
  have side : m.atomZAt (tether n) = 6 := base_carbon n true high (small_tether n)
  have lookup := RawExpandedIntakeConstruction.atomAt?_eq_hydrogen_of_atomCount_le (skeleton n true high) (8*n+35)
    (by rw [(heavy_counts ..).1]) (by change _ < m.atomCount; rw [show m.atomCount = _ from PartnerHydrogenInventory.expanded_size ..]; omega)
  have hyd : m.atomZAt (8*n+35) = 1 := by simp [m,molecularGraph,atomZAt,lookup,AtomSpec.aliphatic,Element.atomicNumber]
  apply List.perm_singleton.mp
  simpa [donorSites,arms,side,hyd] using perm

theorem order (n : Nat) (high right : Bool) (j : Fin (n+3)) :
    order? n high right j = some (atomOrder n right true) := by
  let m := opened n high right j
  obtain ⟨t,built,read⟩ := donor_order n high right j
  have arms (r) : m.atomZAt (incoming n r) = 6 := opened_carbon n high right j _ (small_incoming n r)
  have side : m.atomZAt (tether n) = 6 := opened_carbon n high right j _ (small_tether n)
  let g := CappedBondInventory.core (skeleton n true high) (cutAtom n right j) (cutAtom n right j+1)
  have lookup := RawExpandedIntakeConstruction.atomAt?_eq_hydrogen_of_atomCount_le g (8*n+37)
    (by rw [show g.atomCount = _ from size_core ..,(heavy_counts ..).1])
    (by change _ < m.atomCount; rw [show m.atomCount = _ from (sizes ..).1]; omega)
  have hyd : m.atomZAt (8*n+37) = 1 := by
    change g.withExplicitHydrogens.atomZAt _ = _
    simp [atomZAt,lookup,AtomSpec.aliphatic,Element.atomicNumber]
  simp only [order?,built,bind,Option.bind_some,read,hydrogen_id]
  change some ((openOrder n right).map fun i => if m.atomZAt i == 1 then 8*n+35 else i) = _
  simp [openOrder,atomOrder,arms,side,hyd]

/-- Build the original ring frame from the two independently opened controls. -/
def plan? (n : Nat) (high : Bool) (left right : Fin (n+3)) : Option BondPlan := do
  let a ← order? n high false left
  let b ← order? n high true right
  return .shared ⟨PartnerBondFrame.axis n,2,n+5,a,b⟩

theorem every_cut_plan (n : Nat) (high : Bool) (left right : Fin (n+3)) :
    plan? n high left right = compile? (molecularGraph n true high) 0 1 false := by
  rw [PartnerCompiledOrder.compiled]
  simp [plan?,order,incomingWins]

theorem original_plan (n : Nat) (high : Bool) :
    candidate? n high = compile? (molecularGraph n true high) 0 1 false := by
  apply DicationOpeningAnchor.plan_of_orders
  intro r
  let j : Fin (n+3) := ⟨n+2,by omega⟩
  have same : chain n high r = opened n high r j := by
    unfold chain opened cutAtom
    rw [show start n (!r)+j.val = start n (!r)+n+2 by dsimp [j]; omega]
  have rewriteOrder : ringOrder? n high r = order? n high r j := by
    unfold ringOrder? order?
    obtain ⟨t,built,read⟩ := donor_order n high r j
    simp only [same,built,bind,Option.bind_some,read,hydrogen_id]
  rw [rewriteOrder,order]

/-- On the saved coordinates, independent cuts give seqTrans on both
placements. Plan equality also allows substitution on every geometry. -/
theorem saved (n : Nat) (high : Bool) (left right : Fin (n+3)) :
    (plan? n high left right).bind (BondPlan.outcome? (PartnerCoordinateWitness.coordinates n true high)) =
      some (.enantiomorphicDoubleBond .seqTrans) := by
  rw [every_cut_plan]
  exact PartnerCoordinateWitness.descriptor n true high false

/-- Counting the target copies once agrees with these independent chemical
controls precisely on the direct-Br placement. The saved geometry witnesses
the disagreement for every direct-F ring. -/
theorem counted_once_iff (n : Nat) (high : Bool) (left right : Fin (n+3)) :
    plan? n high left right = compile? (molecularGraph n true high) 0 1 true ↔ high = true := by
  cases high with
  | true =>
    rw [every_cut_plan,PartnerCompiledOrder.compiled,PartnerCompiledOrder.compiled]
    simp [incomingWins]
  | false =>
    simp only [Bool.false_eq_true,iff_false]
    intro eq
    have test := saved n false left right
    rw [eq] at test
    have other := PartnerCoordinateWitness.descriptor n true false true
    change (compile? (molecularGraph n true false) 0 1 true).bind
      (BondPlan.outcome? (PartnerCoordinateWitness.coordinates n true false)) =
      some (.enantiomorphicDoubleBond .seqCis) at other
    rw [other] at test
    cases test

end CappedDicationPlan
assert_kernel_only CappedDicationPlan.order
assert_kernel_only CappedDicationPlan.every_cut_plan
assert_kernel_only CappedDicationPlan.original_plan
assert_kernel_only CappedDicationPlan.saved
assert_kernel_only CappedDicationPlan.counted_once_iff
