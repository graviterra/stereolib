import PartnerComponentTotal

namespace PartnerComponentReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open PartnerRingTopology
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private PartnerDepth.Molecules.checkOccurrence from PartnerDepth

/-- Read all four rays under both target-copy policies. On the policy paired
with each scaffold, also recover the exact first unequal halogen address. -/
private def replay : IO Unit := do
  for n in [0,4,9] do
    for once in [false,true] do
      for high in [false,true] do
        let m := molecularGraph n once high
        let some root := comparisonRoot? m 0 | throw (IO.userError "missing root")
        let edge := RingCoreCopies.joins [(0,1)]
        for policy in [false,true] do
          let view := RingCoreCopies.project edge (fun a b => policy && edge a b) root
          for right in [false,true] do
            let start := if right then 5+(n+4) else 5
            let path := List.range' start (n+4) ++ [2]
            let some rays := RingAlkeneAuxiliary.donorRays? m 0 path view |
              throw (IO.userError s!"missing donor rays at {(n,once,high,policy,right)}")
            unless rays.length == 4 && rays.all (fun r => r.key.complete) &&
                decide ((rays.map (·.atom)).Perm (m.writtenNeighbors 2)) do
              throw (IO.userError s!"incomplete donor inventory at {(n,once,high,policy,right)}")
            if policy == once then PartnerDepth.Molecules.checkOccurrence n high right m view
    IO.println s!"ring={2*n+10}: 16 donor visits, 64 complete keys, 8 first halogen addresses at sphere {2*n+8}"

#eval replay
end PartnerComponentReplay
