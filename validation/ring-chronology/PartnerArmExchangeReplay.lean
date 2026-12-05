import PartnerNearPlan

namespace PartnerArmExchangeReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary
open PartnerRingTopology PartnerArmExchange PartnerArmDonorRecords PartnerFourRayOrder
open private comparisonRoot? exterior? constitution? armWithDonors? tetraOrderIn? from TetraStereo.Engine.RingAlkeneAuxiliary
open private relabelBond from TetraStereo.Examples.CumuleneRingFamily
open private projected from PartnerCopyForks
open private compile? from TetraStereo.Engine.RingMonoalkeneCopyAudit

private def replay : IO Unit := do
  for n in [0,3,7] do
    let mut plans := 0
    let mut heights := []
    for once in [false,true] do
      for high in [false,true] do
        let m := molecularGraph n once high
        let f := exchange n
        unless (List.range m.atomCount).all (fun v => f (f v) == v && m.atomAt? (f v) == m.atomAt? v) &&
            ((m.bonds.map (relabelBond f)).isPerm m.bonds) do
          throw (IO.userError "exchange changed atom or bond records")
        let a := start n false
        let b := start n true
        unless exterior? m 0 1 == some (a,b) && constitution? m 0 a b == some .eq do
          throw (IO.userError "exterior or constitution")
        let some root := comparisonRoot? m 0 | throw (IO.userError "comparison root")
        let arm := fun v => armWithDonors? m (fun _ _ _ => some none) v root
        let some (l,[(ax,x)]) := arm a | throw (IO.userError "left arm")
        let some (r,[(ay,y)]) := arm b | throw (IO.userError "right arm")
        unless l == r && !l.isEmpty && l.all List.isEmpty && ax == ay && ax == List.replicate (n+4) 0 &&
            x == donorNode n false && y == donorNode n true do throw (IO.userError "layer or donor mismatch")
        heights := heights ++ [l.length]
        for s in [false,true] do
          let view := projected s root
          let some first := tetraOrderIn? m view x | throw (IO.userError "left internal sort")
          let some second := tetraOrderIn? m view y | throw (IO.userError "right internal sort")
          let wins := incomingWins once high s
          unless first == atomOrder n false wins && second == atomOrder n true wins &&
              compile? m 0 1 s == some (.shared ⟨PartnerBondFrame.axis n,2,n+5,first,second⟩) do
            throw (IO.userError s!"unexpected compiler outcome {reprStr (n,once,high,s)}")
          plans := plans+1
    IO.println s!"ring {2*n+10}: 4 expanded graph exchanges, constitutional ties, ordered exterior pairs and matching donor records; Rule 3 heights {heights}; {plans} exact compiled plans"

#eval replay
end PartnerArmExchangeReplay
