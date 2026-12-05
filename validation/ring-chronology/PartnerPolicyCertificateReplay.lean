import PartnerPolicyCertificate

namespace PartnerPolicyCertificateReplay
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary RingMonoalkeneCopyAudit
open LocalizedGenericMarkedRecalculation SharedFrameCertificate SharedFrameSeparation
open PartnerRingTopology PartnerCoordinateWitness
open private geom from PartnerDepth

private def variants (f : RingAlkeneAuxiliary.Frame) (a b c d : Nat) : List SharedHandFrame :=
  let l := [a,b,c,d]
  let r := [b,a,c,d]
  [⟨f,8,2,l,l⟩,⟨f,8,2,l,r⟩,⟨f,8,2,r,l⟩]

private def faces : IO Unit := do
  let mut checked := 0
  let mut certified := 0
  let mut flatOnly := 0
  for x in [2,3,4,5] do
    for y in [2,3,4,5] do
      if x == y then continue
      let f : RingAlkeneAuxiliary.Frame := ⟨0,1,2,3,x,y⟩
      let g := probe f
      unless (f.measure g).isSome do throw (IO.userError "unmeasured face")
      for (a,b,c,d) in [(0,1,2,3),(2,3,4,5),(4,5,6,7)] do
        unless (readback? g [a,b,c,d]).isSome do throw (IO.userError "unmeasured donor")
        let outside := [a,b,c,d].find? fun i => !(SharedPlanarWitness.atoms f).contains i
        let pg := SharedPlanarWitness.planarProbe f (outside.getD 9)
        unless (f.measure pg).isSome && ((readback? pg [a,b,c,d]).isSome == outside.isSome) do
          throw (IO.userError "planar measurements")
        let orders := variants f a b c d
        for l in orders do
          for r in orders do
            let ok := (pair l r).shared?.isSome
            unless ok == (l.outcome? g == r.outcome? g) do throw (IO.userError "certificate or separating map")
            unless (l.outcome? pg == r.outcome? pg) == (ok || outside.isNone) do
              throw (IO.userError "planar agreement criterion")
            if !ok && outside.isNone then flatOnly := flatOnly+1
            if ok then certified := certified+1
            checked := checked+1
  IO.println s!"12 indexed faces, including single and double reference overlaps: {checked} comparisons, {certified} accepted, {checked-certified} distinguished on the constructed geometry"
  IO.println s!"{flatOnly} rejected pairs have the same undefined outcome when exact face planarity forces all four donor neighbours into the plane"

private def family : IO Unit := do
  for n in [0,3] do
    for once in [false,true] do
      for high in [false,true] do
        let m := molecularGraph n once high
        let geometry := geom m n
        let g := fun i : Nat => geometry.positions[i]?
        let ps := PartnerPolicyCertificate.plans n once high
        let (keep,counted) := ps.read g
        let admitted := supported m 0 1
        let publicValue := RingMonoalkeneCopyAudit.stereoFromRaw? m geometry 0 1
        unless ps.shared?.isSome == (high == once) && admitted == once &&
            (keep == counted) == (high == once) && keep.isSome && counted.isSome &&
            publicValue == (if once && high then some (.enantiomorphicDoubleBond .seqTrans) else none) do
          throw (IO.userError s!"unexpected molecular result for {reprStr (n,once,high)}")
    IO.println s!"ring {2*n+10}: certificate accepts neutral F and dication Br; only dication Br has a public assignment (seqTrans)"

#eval faces
#eval family
end PartnerPolicyCertificateReplay
