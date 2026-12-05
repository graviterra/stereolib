import RingOpeningDonor
import PartnerPublicHorizon

/-! Independent open-chain donor controls for the two halogen placements of the dication. -/
namespace DicationOpening
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary
open PartnerRingTopology PartnerFourRayOrder
open private tetraOrderIn? comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private compile? from TetraStereo.Engine.RingMonoalkeneCopyAudit
open private geom from PartnerDepth

private def chain (n : Nat) (high right : Bool) :=
  let a := start n (!right) + n + 2
  RingOpeningDonor.cutAndCap (PartnerDepth.Molecules.skeleton n true high) a (a+1)

private def ringOrder? (n : Nat) (high right : Bool) := do
  let m := molecularGraph n true high
  let c := chain n high right
  let t ← RingCoreCopies.occurrenceTree? c (c.atomCount+2) (canonicalCenterRoot 2)
  let ids ← tetraOrderIn? c t (canonicalCenterRoot 2)
  let [h] := (m.writtenNeighbors 2).filter (fun i => m.atomZAt i == 1) | none
  return ids.map fun i => if c.atomZAt i == 1 then h else i

private def candidate? (n : Nat) (high : Bool) : Option BondPlan := do
  let a ← ringOrder? n high false
  let b ← ringOrder? n high true
  return .shared ⟨PartnerBondFrame.axis n,2,n+5,a,b⟩

private def inspectOpen : IO Unit := do
  for n in [0,3,6] do
    for high in [false,true] do
      let m := molecularGraph n true high
      for right in [false,true] do
        let c := chain n high right
        let some t := comparisonRoot? c 2 | throw (IO.userError "missing complete comparison tree")
        let actual := tetraOrderIn? c t (canonicalCenterRoot 2)
        let expected := atomOrder n right true
        unless c.stereochemicalAdmissible? && actual.isSome && ringOrder? n high right == some expected do
          throw (IO.userError s!"open rank: {n} {high} {right} {actual} {ringOrder? n high right} vs {expected}")
        let some h := (m.writtenNeighbors 2).find? (fun i => m.atomZAt i == 1) | throw (IO.userError "missing ring H")
        unless actual.map (List.map (fun i => if c.atomZAt i == 1 then h else i)) == some expected do
          throw (IO.userError "direct tree disagreement")
      let g := (geom m n).positions
      let read := fun (p : Option BondPlan) => p.bind (BondPlan.outcome? (fun i => g[i]?))
      let candidate := read (candidate? n high)
      unless candidate == some (.enantiomorphicDoubleBond .seqTrans) &&
          candidate == read (compile? m 0 1 false) &&
          read (compile? m 0 1 true) == some (.enantiomorphicDoubleBond (if high then .seqTrans else .seqCis))
          do throw (IO.userError "bond discrepancy")
      IO.println s!"ring {2*n+10}, direct Br {high}: both open-chain donor orders recovered, seqTrans"
#eval inspectOpen
end DicationOpening
