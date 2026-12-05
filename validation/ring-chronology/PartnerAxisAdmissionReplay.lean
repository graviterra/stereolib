import PartnerAxisAdmission

namespace PartnerAxisAdmissionReplay
open TetraStereo.OneCenter TetraStereo.Engine PartnerRingTopology
open private geom from PartnerDepth

/-- Enumerate both vertex classes independently of the production graph search. -/
private def separatingColourExists (m : RawMolecule) (p q : Nat) : Bool :=
  (List.range 16).any fun colour =>
    !colour.testBit p && colour.testBit q &&
    m.bonds.all fun e => colour.testBit e.source == colour.testBit e.target || e.connects p q

private def graphs : IO Unit := do
  let pairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let mut accepted := 0
  let mut checked := 0
  for mask in List.range 64 do
    let es := pairs.zipIdx.filterMap fun ((a,b),i) =>
      if mask.testBit i then some (RawBond.mk a b .single) else none
    for bonds in [es,es.reverse.map (fun e => {e with source := e.target, target := e.source})] do
      let m : RawMolecule := { atoms := List.replicate 4 (AtomSpec.aliphatic .C), bonds }
      for p in List.range 4 do
        for q in List.range 4 do
          let actual := (RingAxisCut.partition? m p q).isSome
          unless actual == separatingColourExists m p q do
            throw (IO.userError s!"cut mismatch on graph {mask}, endpoints {p} and {q}")
          if actual then accepted := accepted+1
          checked := checked+1
  IO.println s!"64 labelled four-vertex graphs, two bond orders/orientations, all ordered endpoint pairs: {checked} checks, {accepted} accepted"

private def family : IO Unit := do
  for n in [0,3,6] do
    for once in [false,true] do
      for high in [false,true] do
        let m := molecularGraph n once high
        let cut := (RingAxisCut.partition? m 0 1).isSome
        let axis := RingMonoalkeneReport.Exocyclic.exocyclicAxis m 0 1
        let admitted := RingMonoalkeneCopyAudit.supported m 0 1
        let value := RingMonoalkeneCopyAudit.stereoFromRaw? m (geom m n) 0 1
        unless cut && axis && admitted == once &&
            value == (if once && high then some (.enantiomorphicDoubleBond .seqTrans) else none) do
          throw (IO.userError s!"molecular mismatch at n={n}, once={once}, high={high}")
        IO.println s!"ring={2*n+10} dication={once} directBr={high} cut={cut} exocyclic={axis} admitted={admitted} public={repr value}"

#eval graphs
#eval family
end PartnerAxisAdmissionReplay
