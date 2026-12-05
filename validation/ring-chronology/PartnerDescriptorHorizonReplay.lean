import PartnerDescriptorHorizon

namespace PartnerDescriptorHorizonReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary
open PartnerCoordinateWitness PartnerDescriptorHorizon PartnerRingTopology
open private donorPath from PartnerHalogenSpheres
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private projected from PartnerCopyForks
open private observe from PartnerDescriptorHorizon

private def readRows (n : Nat) (once high right : Bool) : Option (Rows × Rows) := do
  let m := molecularGraph n once high
  let root ← comparisonRoot? m 0
  let rays ← donorRays? m 0 (donorPath n right) (projected once root)
  return (rays.map (observe (2*n+7)),rays.map (observe (2*n+8)))

private def replay : IO Unit := do
  for n in [0,2,6] do
    for once in [false,true] do
      let g := coordinates n once false
      let low := run n once false once g
      let high := run n once true once g
      unless low == some (.enantiomorphicDoubleBond .seqCis) &&
          high == some (.enantiomorphicDoubleBond .seqTrans) do throw (IO.userError "compiled descriptors")
      for right in [false,true] do
        let some (a,b) := readRows n once false right | throw (IO.userError "first placement")
        let some (x,y) := readRows n once true right | throw (IO.userError "second placement")
        unless a.isPerm x && !(b.isPerm y) do throw (IO.userError "wrong first changed sphere")
        unless right || ((classify n a).isNone && classify n b == low && classify n y.reverse == high) do
          throw (IO.userError "prefix classifier disagrees with molecular readback")
    IO.println s!"ring {2*n+10}: both scaffolds and donor approaches agree through sphere {2*n+7}; sphere {2*n+8} separates the two placements; seqCis and seqTrans verified"

#eval replay
end PartnerDescriptorHorizonReplay
