import PartnerDonorHand

namespace PartnerExactDonorReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary RingRationalLigand
open CertifiedLocalizedCIPInput LocalizedGenericMarkedRecalculation
open PartnerRingTopology PartnerDonorBranches
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private projected from PartnerCopyForks
open private donorPath from PartnerHalogenSpheres

open private geom from PartnerDepth

private def replay : IO Unit := do
  for n in [0,1,6] do
    let mut matchedCount := 0
    let mut mismatchCount := 0
    for once in [false,true] do
      for high in [false,true] do
        let m := molecularGraph n once high
        let some root := comparisonRoot? m 0 | throw (IO.userError "missing source tree")
        let g := (geom m n).positions
        for s in [false,true] do
          for right in [false,true] do
            let some rays := donorRays? m 0 (donorPath n right) (projected s root) | throw (IO.userError "missing donor")
            let [a] := rays.filter (·.atom == incoming n right) | throw (IO.userError "ambiguous incoming ray")
            let [b] := rays.filter (·.atom == tether n) | throw (IO.userError "ambiguous tether ray")
            let x := mapCanonicalAtomicLayers a.key.rule1a
            let y := mapCanonicalAtomicLayers b.key.rule1a
            let some i := (List.range (max x.length y.length)).find? (fun j => x[j]? != y[j]?)
              | throw (IO.userError "unexpected full tie")
            let same := once == s
            let sphere := if same then 2*n+8 else n+6
            let wins := if same then high else once
            let sign := if wins then Ordering.gt else .lt
            unless rays.length == 4 && i+1 == sphere && compareTable (x.take (i+1)) (y.take (i+1)) == sign &&
                compareSparseCanonicalLayers compareCIPAtomicLabel a.key.rule1a b.key.rule1a == sign &&
                donorRayBefore m a b == wins && donorRayBefore m b a == !wins do
              throw (IO.userError s!"donor disagreement {reprStr (n,once,s,high,right,i+1)}")
            let some ids := projectedDonorOrder? m 0 (donorPath n right) (projected s root) | throw (IO.userError "missing order")
            let last := incoming n (!right)
            let expected := if wins then [a.atom,b.atom,last,8*n+35] else [b.atom,a.atom,last,8*n+35]
            let hand := if wins != right then RS.S else RS.R
            unless ids == expected && readback? (fun i => g[i]?) ids == some hand &&
                readback? (mirror (fun i => g[i]?)) ids == some hand.swap do
              throw (IO.userError s!"frame or hand mismatch {reprStr (n,once,s,high,right,ids,hand)}")
            if same then matchedCount := matchedCount+1 else mismatchCount := mismatchCount+1
    IO.println s!"ring {2*n+10}, matched {matchedCount} at donor sphere {2*n+8}, mismatched {mismatchCount} at donor sphere {n+6}, all four ranked atoms, both comparison orders and reflected donor hands verified"

#eval replay
end PartnerExactDonorReplay
