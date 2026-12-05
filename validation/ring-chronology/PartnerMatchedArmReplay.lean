import PartnerMatchedFork

namespace PartnerMatchedArmReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary RingRationalLigand
open PartnerRingTopology PartnerDonorBranches PartnerPendantPaths PartnerPendantInventory
open private source children comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private donorPath from PartnerHalogenSpheres
open private projected from PartnerCopyForks
open private readSide from PartnerComponentTotal
open private stack from TetraStereo.Engine.RingRationalLigand

private def key (m : RawMolecule) (view t : CanonicalSourceTree) : IO Table := do
  let some k := readSide m (2*m.atomCount+3) 1 view t | throw (IO.userError "missing component")
  return PartnerLocalPrefix.table k

private def checkPair (a b : Table) (sphere : Nat) (expected : Ordering) : IO Unit := do
  unless a.take (sphere-1) == b.take (sphere-1) &&
      compareTable (a.take sphere) (b.take sphere) == expected && compareTable a b == expected do
    throw (IO.userError s!"first unequal sphere or complete order disagrees at {sphere}")

private def armRows (k z : Nat) : Table := Id.run do
  let mut rows : Table := [[([],if k == 0 then z else 6)]]
  for j in List.range k do
    let stem := List.replicate j 0
    rows := rows ++ [[(stem++[0],if j+1 == k then (z : ℚ) else 6),(stem++[1],1),(stem++[2],1)]]
  return rows

private def partner (n : Nat) (once high right remote : Bool) (view : CanonicalSourceTree) : IO Table := do
  let m := molecularGraph n once high
  let some c := RingTwoSidedDonors.follow? (toPartner n remote right) ⟨view,none⟩
    | throw (IO.userError "missing partner")
  let mut components := #[]
  for viaO in [false,true] do
    let some p := RingTwoSidedDonors.follow? (approach n remote viaO right) ⟨view,none⟩
      | throw (IO.userError "missing arm parent")
    let [u] := (children p.tree).filter (fun t => (source t).atom == first n remote viaO && !(source t).forcedLeaf)
      | throw (IO.userError "ambiguous arm carbon")
    let got ← key m view u
    unless got == armRows (count n viaO) (marker remote viaO high) do throw (IO.userError "wrong alkyl key")
    if viaO then
      let oxygen ← key m view p.tree
      unless oxygen == stack 8 [got] do throw (IO.userError "wrong complete ether key")
      components := components.push oxygen
    else components := components.push got
  let actual ← key m view c.tree
  let extra : List Table := if once then [] else [[[([],6)]]]
  unless actual == stack 6 (components.toList ++ extra) do throw (IO.userError "wrong complete partner key")
  return actual

private def replay : IO Unit := do
  for n in [0,4,10] do
    let mut cases := 0
    for once in [false,true] do
      for high in [false,true] do
        let m := molecularGraph n once high
        let some root := comparisonRoot? m 0 | throw (IO.userError "missing tree")
        let view := projected once root
        for right in [false,true] do
          let target ← partner n once high right false view
          let remote ← partner n once high right true view
          let sign := if high then Ordering.gt else .lt
          checkPair target remote (n+3) sign
          let some rays := donorRays? m 0 (donorPath n right) view | throw (IO.userError "missing donor")
          let some a := rays.find? (·.atom == incoming n right) | throw (IO.userError "missing incoming ray")
          let some b := rays.find? (·.atom == tether n) | throw (IO.userError "missing tether")
          checkPair (mapCanonicalAtomicLayers a.key.rule1a) (mapCanonicalAtomicLayers b.key.rule1a) (2*n+8) sign
          cases := cases+1
    IO.println s!"ring {2*n+10}: {cases} matched comparisons, partner sphere {n+3}, donor sphere {2*n+8}; full carbon, ether and partner keys verified"

#eval replay
end PartnerMatchedArmReplay
