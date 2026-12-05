import DicationOpeningAnchor
import OpeningMotifCertificate

namespace DicationOpeningMotif
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule OpeningPriorityCertificate OpeningMotifCertificate
open PartnerRingTopology PartnerFourRayOrder

/-- Recognize the three corridors on the raw, independently rooted open
molecule; map its donor hydrogen back onto the original ring. -/
private def recovered? (n : Nat) (high right : Bool) (offset : Fin (n+3)) := do
  let a := start n (!right) + offset.val
  let chain := RingOpeningDonor.cutAndCap (PartnerDepth.Molecules.skeleton n true high) a (a+1)
  let tree ← RingCoreCopies.occurrenceTree? chain (chain.atomCount+2) (canonicalCenterRoot 2)
  let m := molecularGraph n true high
  let [h] := (m.writtenNeighbors 2).filter (fun i => m.atomZAt i == 1) | none
  let view : View := ⟨chain,tree,canonicalCenterRoot 2⟩
  let ids ← motif? view (n+4) (n+3-offset.val)
  return ids.map fun i => if chain.atomZAt i == 1 then h else i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem ten_fluorine (right : Bool) (cut : Fin 3) :
    recovered? 0 false right cut = some (atomOrder 0 right true) := by
  cases right <;> fin_cases cut <;> decide +kernel

private def controls : IO Unit := do
  for n in [0,3,6] do
    for right in [false,true] do
      for high in [false,true] do
        for j in [0,n/2+1,n+2] do
          let offset : Fin (n+3) := ⟨j % (n+3),Nat.mod_lt _ (by omega)⟩
          unless recovered? n high right offset == some (atomOrder n right true) do
            throw (IO.userError s!"motif mismatch at n={n} direct Br={high} right={right} offset={j}")
    IO.println s!"ring {2*n+10}: all four donor roles recovered from the local motif at three cut positions on each approach and placement"
#eval controls

end DicationOpeningMotif
assert_kernel_only DicationOpeningMotif.ten_fluorine
