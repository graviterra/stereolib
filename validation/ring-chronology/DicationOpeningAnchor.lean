import DicationOpening

namespace DicationOpeningAnchor
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary
open PartnerRingTopology PartnerFourRayOrder
open private ringOrder? candidate? chain from DicationOpening
open private compile? from TetraStereo.Engine.RingMonoalkeneCopyAudit

/-- Matching the two direct open-chain orders suffices to identify the whole
ring plan for every geometry, at any size and either halogen placement. -/
theorem plan_of_orders (n : Nat) (high : Bool)
    (orders : ∀ right, ringOrder? n high right = some (atomOrder n right true)) :
    candidate? n high = compile? (molecularGraph n true high) 0 1 false := by
  rw [PartnerCompiledOrder.compiled]
  simp [candidate?,orders,incomingWins]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem ten_fluorine (right : Bool) :
    ringOrder? 0 false right = some (atomOrder 0 right true) := by
  cases right <;> decide +kernel

theorem ten_fluorine_plan :
    candidate? 0 false = compile? (molecularGraph 0 true false) 0 1 false :=
  plan_of_orders 0 false ten_fluorine

theorem ten_fluorine_saved :
    (candidate? 0 false).bind (BondPlan.outcome? (PartnerCoordinateWitness.coordinates 0 true false)) =
      some (.enantiomorphicDoubleBond .seqTrans) := by
  rw [ten_fluorine_plan]
  exact PartnerCoordinateWitness.descriptor 0 true false false

open private tetraOrderIn? from TetraStereo.Engine.RingAlkeneAuxiliary

/-- Each opposite arm in the ten-membered ring contains four methylenes,
so there are three bonds between consecutive methylenes available to open. -/
private def alternativeOrder? (right : Bool) (cut : Fin 3) := do
  let a := start 0 (!right) + cut.val
  let c := RingOpeningDonor.cutAndCap (PartnerDepth.Molecules.skeleton 0 true false) a (a+1)
  let t ← RingCoreCopies.occurrenceTree? c (c.atomCount+2) (canonicalCenterRoot 2)
  let ids ← tetraOrderIn? c t (canonicalCenterRoot 2)
  let [h] := ((molecularGraph 0 true false).writtenNeighbors 2).filter
    (fun i => (molecularGraph 0 true false).atomZAt i == 1) | none
  return ids.map fun i => if c.atomZAt i == 1 then h else i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem every_internal_cut (right : Bool) (cut : Fin 3) :
    alternativeOrder? right cut = some (atomOrder 0 right true) := by
  cases right <;> fin_cases cut <;> decide +kernel

end DicationOpeningAnchor
assert_kernel_only DicationOpeningAnchor.plan_of_orders
assert_kernel_only DicationOpeningAnchor.ten_fluorine
assert_kernel_only DicationOpeningAnchor.ten_fluorine_plan
assert_kernel_only DicationOpeningAnchor.ten_fluorine_saved
assert_kernel_only DicationOpeningAnchor.every_internal_cut
