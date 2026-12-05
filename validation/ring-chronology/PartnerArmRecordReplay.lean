import PartnerArmDonorRecords

namespace PartnerArmRecordReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary
open PartnerRingTopology PartnerFourRayOrder PartnerArmDonorRecords
open private armWithDonors? constitution? tetraOrderIn? comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private projected from PartnerCopyForks

private def replay : IO Unit := do
  for n in [0,2,5] do
    let mut records := 0
    let mut sorts := 0
    for once in [false,true] do
      for high in [false,true] do
        let m := molecularGraph n once high
        let some root := comparisonRoot? m 0 | throw (IO.userError "missing comparison root")
        let a := start n false
        let b := start n true
        unless constitution? m 0 a b == some .eq do throw (IO.userError "unequal ring arms")
        let read := fun arm => armWithDonors? m (fun _ _ _ => some none) arm root
        let some (ls,[(ax,x)]) := read a | throw (IO.userError "left census")
        let some (rs,[(ay,y)]) := read b | throw (IO.userError "right census")
        unless ls == rs && ax == List.replicate (n+4) 0 && ay == ax &&
            x == donorNode n false && y == donorNode n true && x.depth == n+5 && y.depth == n+5 do
          throw (IO.userError s!"bad arm data {reprStr (n,once,high)}")
        records := records+2
        for s in [false,true] do
          for (side,node) in [(false,x),(true,y)] do
            unless tetraOrderIn? m (projected s root) node == some (atomOrder n side (incomingWins once high s)) do
              throw (IO.userError s!"internal order {reprStr (n,once,high,s,side)}")
            sorts := sorts+1
    IO.println s!"ring {2*n+10}: {records} singleton arm records, {n+4} zero slots, donor at sphere {n+5}; constitutional and Rule 3 ties on 4 graphs; {sorts} internal tetrahedral orders verified"

#eval replay
end PartnerArmRecordReplay
