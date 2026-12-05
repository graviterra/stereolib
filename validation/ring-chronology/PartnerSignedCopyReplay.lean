import PartnerSignedCopyDecision

/-! Replay the asserted *entire addressed prefixes* from the production donor API. -/
namespace PartnerSignedCopyReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary
open PartnerRingTopology PartnerDonorBranches
open private source comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private donorPath from PartnerHalogenSpheres
open private projected from PartnerCopyForks

-- Independent construction from the slot occupied by the sole continuing carbon.
private def reference (k : Nat) (suppress : Bool) : RingRationalLigand.Table := Id.run do
  let mut result := [[([],6)]]
  for j in List.range k do
    let p := List.replicate j 0
    result := result ++ [[(p++[0],6),(p++[1],1),(p++[2],1)]]
  let p := List.replicate k 0
  return result ++ [[(p++[0],6),(p++[1],6)] ++ (if suppress then [] else [(p++[2],6)])]

private def replay : IO Unit := do
  for n in [1,4,9] do
    let k := n+4
    let mut matched := 0
    let mut mismatch := 0
    for once in [false,true] do
      for high in [false,true] do
        let m := molecularGraph n once high
        let some root := comparisonRoot? m 0 | throw (IO.userError "missing source tree")
        for s in [false,true] do
          for right in [false,true] do
            let some rays := donorRays? m 0 (donorPath n right) (projected s root) | throw (IO.userError "missing donor")
            let some a := rays.find? (·.atom == incoming n right) | throw (IO.userError "missing incoming ray")
            let some b := rays.find? (·.atom == tether n) | throw (IO.userError "missing tether")
            let x := mapCanonicalAtomicLayers a.key.rule1a
            let y := mapCanonicalAtomicLayers b.key.rule1a
            unless x.take (k+2) == reference k s && y.take (k+2) == reference k once do
              throw (IO.userError s!"prefix disagreement {reprStr (n,once,high,s,right)}")
            if s == once then
              unless x.take (k+2) == y.take (k+2) do throw (IO.userError "matched forks split")
              matched := matched + 1
            else
              let expected := if once then Ordering.gt else .lt
              unless x.take (k+1) == y.take (k+1) && x.take (k+2) != y.take (k+2) &&
                  compareSparseCanonicalLayers compareCIPAtomicLabel a.key.rule1a b.key.rule1a == expected &&
                  donorRayBefore m a b == once do throw (IO.userError "signed first difference")
              mismatch := mismatch + 1
    IO.println s!"ring {2*n+10}, sphere {n+6}, {matched} matched ties through cutoff, {mismatch} signed first differences"

#eval replay
end PartnerSignedCopyReplay
