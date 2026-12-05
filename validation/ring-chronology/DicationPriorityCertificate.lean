import OpeningPriorityCertificate
import DicationOpeningAnchor

/-! Find the first sphere sufficient to compare the complete donor priorities
of a dication and its independently rooted methyl-capped opening. -/
namespace DicationPriorityCertificate
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule OpeningPriorityCertificate
open PartnerRingTopology PartnerArmDonorRecords
open private projected from PartnerCopyForks

/-- Offset zero cuts between the first and second carbon of the opposite arm.
There are n+3 possible internal methylene–methylene bonds. -/
private def views? (n : Nat) (high right once : Bool) (offset : Fin (n+3)) := do
  let ring := molecularGraph n true high
  let a := start n (!right) + offset.val
  let chain := RingOpeningDonor.cutAndCap (PartnerDepth.Molecules.skeleton n true high) a (a+1)
  let closed ← RingCoreCopies.occurrenceTree? ring (ring.atomCount+2) (canonicalCenterRoot 0)
  let opened ← RingCoreCopies.occurrenceTree? chain (chain.atomCount+2) (canonicalCenterRoot 2)
  let [h] := (ring.writtenNeighbors 2).filter (fun i => ring.atomZAt i == 1) | none
  let ringView : View := ⟨ring,projected once closed,donorNode n right⟩
  let chainView : View := ⟨chain,opened,canonicalCenterRoot 2⟩
  return (ringView,chainView,fun i => if chain.atomZAt i == 1 then h else i)

private def read? (n : Nat) (high right once : Bool) (offset : Fin (n+3)) (d : Nat) := do
  let (ring,chain,align) ← views? n high right once offset
  certificate? ring chain align d

private def replay : IO Unit := do
  for n in [0,3,6] do
    let mut count := 0
    for high in [false,true] do
      for right in [false,true] do
        for once in [false,true] do
          for offset in List.finRange (n+3) do
            let some (ring,chain,align) := views? n high right once offset | throw (IO.userError "missing views")
            let horizon := if once then 2*n+8 else n+6
            let verdict := !once || high
            let atSphere := certificate? ring chain align
            unless atSphere (horizon-1) == none && atSphere horizon == some verdict do
              throw (IO.userError s!"n={n} Br={high} right={right} omit={once} cut={offset.val} before={atSphere (horizon-1)} expected={atSphere horizon}")
            count := count+1
    IO.println s!"ring {2*n+10}: {count} opening comparisons, retained horizon {n+6}, omitted horizon {2*n+8}"
#eval replay
end DicationPriorityCertificate
