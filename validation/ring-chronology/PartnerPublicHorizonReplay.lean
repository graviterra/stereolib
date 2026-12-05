import PartnerPublicHorizon

namespace PartnerPublicHorizonReplay
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary
open PartnerRingTopology PartnerDescriptorHorizon PartnerPublicHorizon
open private geom from PartnerDepth
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private projected from PartnerCopyForks
open private donorPath from PartnerHalogenSpheres
open private observe from PartnerDescriptorHorizon

private def views (n : Nat) (high policy right : Bool) : Option (Rows × Rows) := do
  let m := molecularGraph n true high
  let t ← comparisonRoot? m 0
  let rays ← donorRays? m 0 (donorPath n right) (projected policy t)
  return (rays.map (observe (2*n+7)),rays.map (observe (2*n+8)))

private def packets (g : SpatialConfiguration) : List (SpatialConfiguration × Option StereoOutcome) :=
  [(g,some (.enantiomorphicDoubleBond .seqTrans)),
   (⟨g.positions.map CartesianPoint3.reflectX⟩,some (.enantiomorphicDoubleBond .seqCis)),
   (⟨g.positions.map (fun p => {p with z := 0})⟩,none),
   (⟨g.positions.dropLast⟩,none)]

private def replay : IO Unit := do
  for n in [0,3,6] do
    for policy in [false,true] do
      for right in [false,true] do
        let some (loF,_) := views n false policy right | throw (IO.userError "missing F donor rays")
        let some (loBr,_) := views n true policy right | throw (IO.userError "missing Br donor rays")
        unless loF.isPerm loBr do throw (IO.userError "halogen placement visible too early")
    let g := geom (molecularGraph n true true) n
    for high in [false,true] do
      let m := molecularGraph n true high
      unless RingMonoalkeneCopyAudit.supported m 0 1 do throw (IO.userError "dication admission")
      let some (_,enough) := views n high true false | throw (IO.userError "missing deciding view")
      for (packet,brExpected) in packets g do
        let predicted := predictFromRows n packet enough.reverse
        let actual := RingMonoalkeneCopyAudit.stereoFromRaw? m packet 0 1
        unless predicted == actual && actual == (if high then brExpected else none) do
          throw (IO.userError s!"prediction mismatch at n={n}, Br={high}")
    IO.println s!"ring {2*n+10}: both copy policies on both approaches agree across placements through sphere {2*n+7}; sphere {2*n+8} predicts the public reader for both placements on saved, reflected, coplanar and truncated packets"

#eval replay
end PartnerPublicHorizonReplay
