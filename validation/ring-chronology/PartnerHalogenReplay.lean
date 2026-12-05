import PartnerDonorHalogens

namespace PartnerHalogenReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary
open PartnerRingTopology PartnerDonorBranches PartnerTetherForks PartnerHalogenSpheres
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private donorPath from PartnerHalogenSpheres

private def slot? (k : CanonicalBranchKey) (d atom z : Nat) : Option (List Nat) := do
  let [entry] := (k.sourceNodes.getD d []).filter (fun e => e.2.atom == atom && !e.2.forcedLeaf) | none
  guard ((k.rule1a.getD d []).contains (entry.1,⟨z,1⟩))
  return entry.1

private def replay : IO Unit := do
  for n in [0,4,9] do
    let d := 2*n+7
    for once in [false,true] do
      for policy in [false,true] do
        let mut observations := #[]
        for high in [false,true] do
          let m := molecularGraph n once high
          let some t := comparisonRoot? m 0 | throw (IO.userError "missing tree")
          let edge := RingCoreCopies.joins [(0,1)]
          let view := RingCoreCopies.project edge (fun a b => policy && edge a b) t
          for right in [false,true] do
            let some rays := donorRays? m 0 (donorPath n right) view | throw (IO.userError "failed donor read")
            let some a := rays.find? (·.atom == incoming n right) | throw (IO.userError "missing incoming ray")
            let some b := rays.find? (·.atom == tether n) | throw (IO.userError "missing tether ray")
            let some pa := slot? a.key d (alkeneArm n+(n+1)) (if high then 35 else 9) | throw (IO.userError "missing incoming label")
            let some pb := slot? b.key d (haloArm n+(n+1)) 17 | throw (IO.userError "missing tether label")
            let some first := (List.range (d+1)).find? (fun j => a.key.rule1a[j]? != b.key.rule1a[j]?) |
              throw (IO.userError "no differing layer up to the predicted sphere")
            let expected := List.replicate (n+5) 0 ++ [1] ++ List.replicate (n+1) 0
            unless rays.length == 4 && pa == expected && pb == expected do
              throw (IO.userError s!"unexpected rank address or ray count at {(n,once,policy,high,right)}: {pa}, {pb}")
            if policy == once then
              let row := (a.key.rule1a.getD d []).zip (b.key.rule1a.getD d [])
              let some (x,y) := row.find? (fun e => e.1 != e.2) | throw (IO.userError "missing deciding entry")
              unless first == d && x == (pa,⟨if high then 35 else 9,1⟩) && y == (pb,⟨17,1⟩) do
                throw (IO.userError "another entry decided the matched comparison")
            else if first+1 != n+6 then
              throw (IO.userError "unexpected first unequal sphere under mismatched copy treatment")
            observations := observations.push (first+1)
        IO.println s!"ring={2*n+10} remoteSingle={once} suppressTargetCopy={policy}: 4 visits, common marker sphere {d+1}, first unequal spheres {observations}"

#eval replay
end PartnerHalogenReplay
