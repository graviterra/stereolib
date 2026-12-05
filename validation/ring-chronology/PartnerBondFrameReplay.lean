import PartnerBondFrame

namespace PartnerBondFrameReplay
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary
open PartnerRingTopology PartnerFourRayOrder PartnerBondFrame LocalizedGenericMarkedRecalculation
open private compile? from TetraStereo.Engine.RingMonoalkeneCopyAudit
open private geom from PartnerDepth

private def replay : IO Unit := do
  for n in [0,2,5] do
    let mut plans := 0
    for once in [false,true] do
      for high in [false,true] do
        let m := molecularGraph n once high
        let coords := (geom m n).positions
        let g := fun i : Nat => coords[i]?
        for s in [false,true] do
          let some f := frame? n once high s | throw (IO.userError "missing family frame")
          let some (.shared actual) := compile? m 0 1 s | throw (IO.userError "missing compiled shared frame")
          unless actual == f do throw (IO.userError s!"different complete frames {reprStr (n,once,high,s,actual,f)}")
          let label := if incomingWins once high s then SequenceDoubleBondDescriptor.seqTrans else .seqCis
          let wanted := StereoOutcome.enantiomorphicDoubleBond label
          unless f.outcome? g == some wanted &&
              actual.outcome? (mirror g) == some (RingMonoalkeneReport.Exocyclic.reflectBondOutcome wanted) &&
              (actual.outcome? (fun i => if i == 8*n+35 then none else g i)).isNone &&
              (actual.outcome? (fun i => if i == 1 then g 0 else g i)).isNone do
            throw (IO.userError s!"geometry disagreement {reprStr (n,once,high,s)}")
          plans := plans+1
    IO.println s!"ring {2*n+10}: {plans} exact compiled shared frames; original, reflected, missing donor H and collapsed axis verified"

#eval replay
end PartnerBondFrameReplay
