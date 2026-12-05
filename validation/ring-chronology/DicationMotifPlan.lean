import DicationOpeningMotif

namespace DicationMotifPlan
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary
open OpeningPriorityCertificate OpeningMotifCertificate PartnerRingTopology PartnerFourRayOrder
open private recovered? from DicationOpeningMotif
open private ringOrder? candidate? chain from DicationOpening
open private compile? from TetraStereo.Engine.RingMonoalkeneCopyAudit
open private tetraOrderIn? from TetraStereo.Engine.RingAlkeneAuxiliary

private theorem donor {n : Nat} {high right : Bool} {ids : List Nat}
    (hit : recovered? n high right ⟨n+2,by omega⟩ = some ids) :
    ringOrder? n high right = some ids := by
  have align : start n (!right) + (n+2) = start n (!right) + n + 2 := by omega
  dsimp only [recovered?] at hit
  rw [align] at hit
  dsimp only [ringOrder?,chain]
  let a := start n (!right) + n + 2
  generalize RingOpeningDonor.cutAndCap (PartnerDepth.Molecules.skeleton n true high) a (a+1) = c at hit ⊢
  generalize molecularGraph n true high = m at hit ⊢
  cases t : RingCoreCopies.occurrenceTree? c (c.atomCount+2) (canonicalCenterRoot 2) with
  | none => rw [t] at hit; contradiction
  | some tree =>
    simp only [t,bind,Option.bind_some] at hit ⊢
    generalize (m.writtenNeighbors 2).filter (fun i => m.atomZAt i == 1) = hs at hit ⊢
    rcases hs with _|⟨h,_|⟨j,js⟩⟩ <;> try contradiction
    obtain ⟨row,found,ans⟩ := Option.bind_eq_some_iff.mp hit
    exact Option.bind_eq_some_iff.mpr ⟨row,OpeningMotifCertificate.sound found,ans⟩

/-- A successful local atom-inventory check at both openings is sufficient
for equality of the entire bond plans on every coordinate map. -/
theorem plan (n : Nat) (high : Bool)
    (roles : ∀ right, recovered? n high right ⟨n+2,by omega⟩ = some (atomOrder n right true)) :
    candidate? n high = compile? (molecularGraph n true high) 0 1 false :=
  DicationOpeningAnchor.plan_of_orders n high (fun right => donor (roles right))

end DicationMotifPlan
assert_kernel_only DicationMotifPlan.plan
