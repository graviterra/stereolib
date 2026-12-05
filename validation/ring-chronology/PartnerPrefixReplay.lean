import PartnerDecidingSphere

namespace PartnerPrefixReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid RingAlkeneAuxiliary
open PartnerRingTopology PartnerDonorBranches PartnerDecidingSphere
open private source children comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private donorPath from PartnerHalogenSpheres

private def replay : IO Unit := do
  for n in [0,3,10] do
    let h := 2*n+8
    for once in [false,true] do
      let mut observed := #[]
      for high in [false,true] do
        let m := molecularGraph n once high
        let some root := comparisonRoot? m 0 | throw (IO.userError "missing tree")
        for policy in [false,true] do
          let edge := RingCoreCopies.joins [(0,1)]
          let view := RingCoreCopies.project edge (fun a b => policy && edge a b) root
          for right in [false,true] do
            let path := donorPath n right
            let some c := RingTwoSidedDonors.follow? path ⟨view,none⟩ | throw (IO.userError "missing donor")
            let some back := c.back | throw (IO.userError "missing incoming component")
            let [out] := (children c.tree).filter (fun s => (source s).atom == tether n) | throw (IO.userError "ambiguous tether")
            let some rays := donorRays? m 0 path view | throw (IO.userError "missing returned keys")
            let some a := rays.find? (·.atom == incoming n right) | throw (IO.userError "missing incoming ray")
            let some b := rays.find? (·.atom == tether n) | throw (IO.userError "missing tether ray")
            let full := compareSparseCanonicalLayers compareCIPAtomicLabel a.key.rule1a b.key.rule1a
            let some (j,o) := firstDecision? m h back out | throw (IO.userError "no local decision")
            let expected := if policy == once then h else n+6
            let sign := if policy == once then (if high then Ordering.gt else .lt) else (if once then .gt else .lt)
            unless j == expected && o == full && o == sign && firstDecision? m (j-1) back out == none do
              throw (IO.userError s!"wrong cutoff or ordering {reprStr (n,once,high,policy,right,j,o,full,sign)}")
            observed := observed.push (j,o)
      IO.println s!"ring={2*n+10}, remoteSingle={once}, (first sphere, incoming versus tether)={reprStr observed}"

#eval replay
end PartnerPrefixReplay
