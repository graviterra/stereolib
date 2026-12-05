import PartnerFourRayOrder

/-! Occurrence-relative donor hands on any fixed coordinate map. -/
namespace PartnerDonorHand
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary CertifiedLocalizedCIPInput
open LocalizedGenericMarkedRecalculation PartnerRingTopology PartnerFourRayOrder PartnerDonorBranches
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private projected from PartnerCopyForks
open private donorPath from PartnerHalogenSpheres

/-- Read the physical tetrahedron in the order returned by the molecular reader. -/
def hand? (n : Nat) (once high s right : Bool) (g : Geometry) : Option RS := do
  let m := molecularGraph n once high
  let t ← comparisonRoot? m 0
  let ids ← projectedDonorOrder? m 0 (donorPath n right) (projected s t)
  readback? g ids

theorem frame (n : Nat) (once high s right : Bool) (g : Geometry) :
    hand? n once high s right g = readback? g (atomOrder n right (incomingWins once high s)) := by
  obtain ⟨t,built,ordered⟩ := order n once high s right
  simp [hand?,built,ordered]

/-- Under matched treatment, placing Br on the direct arm interchanges
the first two physical priorities, reversing every defined donor hand. -/
theorem halogen_swap (n : Nat) (once s right : Bool) (g : Geometry) :
    hand? n once false s right g = (if s == once then (hand? n once true s right g).map RS.swap
      else hand? n once true s right g) := by
  simp only [frame]
  cases once <;> cases s <;> first | rfl | exact LocalizedMarkedTerminalGaugeSwap.readback_swap12 g _ _ _ _

/-- The two occurrences have opposite hands in the same geometry. The
transposition exchanges physical ring neighbours in slots 1/3 or 2/3. -/
theorem other_route (n : Nat) (once high s : Bool) (g : Geometry) :
    hand? n once high s true g = (hand? n once high s false g).map RS.swap := by
  rw [frame,frame]
  cases incomingWins once high s
  · exact LocalizedMarkedTerminalGaugeSwap.readback_swap23 g _ _ _ _
  · exact LocalizedMarkedTerminalGaugeSwap.readback_swap13 g _ _ _ _

/-- Reflection reverses both physical readings. -/
theorem reflected (n : Nat) (once high s right : Bool) (g : Geometry) :
    hand? n once high s right (mirror g) = (hand? n once high s right g).map RS.swap := by
  rw [frame,frame,readback_mirror]

end PartnerDonorHand
assert_kernel_only PartnerDonorHand.halogen_swap
assert_kernel_only PartnerDonorHand.other_route
assert_kernel_only PartnerDonorHand.reflected
