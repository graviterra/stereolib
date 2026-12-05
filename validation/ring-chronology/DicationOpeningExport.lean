import DicationOpening

namespace DicationOpeningExport
open TetraStereo.OneCenter TetraStereo.Engine
open private chain from DicationOpening
open private geom from PartnerDepth

/-- Export the physical neighbour order and its signed volume, computed
before applying any priority rules. Only the four donor coordinates are used. -/
private def replay : IO Unit := do
  for n in [0,3,6] do
    for high in [false,true] do
      let m := PartnerRingTopology.molecularGraph n true high
      let g := (geom m n).positions
      let [h] := (m.writtenNeighbors 2).filter (fun i => m.atomZAt i == 1)
        | throw (IO.userError "ambiguous ring H")
      for right in [false,true] do
        let c := chain n high right
        let ns := c.writtenNeighbors 2
        let some hand := LocalizedGenericMarkedRecalculation.readback?
          (fun i => g[if c.atomZAt i == 1 then h else i]?) ns | throw (IO.userError "unmeasurable donor")
        IO.println s!"CASE ring{2*n+10}-{if high then "Br" else "F"}-{if right then "right" else "left"}"
        for a in List.range c.atomCount do
          IO.println s!"A {c.atomZAt a} {(c.atoms[a]?.map AtomSpec.charge).get!}"
        for e in c.bonds do IO.println s!"B {e.source} {e.target} {c.bondOrder e.source e.target}"
        IO.println ("T 2 " ++ (if hand == .R then "2 " else "1 ") ++ String.intercalate " " (ns.map toString))
#eval replay
end DicationOpeningExport
