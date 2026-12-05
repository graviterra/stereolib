import PartnerBondReference

/-! Compose both occurrence-relative donor orders with the independently
compiled far reference and the production bond geometry reader. -/
namespace PartnerBondFrame
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open LocalizedGenericMarkedRecalculation RingAlkeneAuxiliary
open PartnerRingTopology PartnerHalogenSpheres PartnerPendantPaths PartnerFourRayOrder
open private comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private projected from PartnerCopyForks
open private donorPath from PartnerHalogenSpheres

def axis (n : Nat) : RingAlkeneAuxiliary.Frame := ⟨0,1,start n false,start n true,entry n false true,alkeneArm n⟩

/-- Assemble a frame using the two molecular donor reads and far-end lookup.
The two ring approaches are supplied in left-then-right order. -/
def frame? (n : Nat) (once high s : Bool) : Option SharedHandFrame := do
  let m := molecularGraph n once high
  let root ← comparisonRoot? m 0
  let view := projected s root
  let a ← projectedDonorOrder? m 0 (donorPath n false) view
  let b ← projectedDonorOrder? m 0 (donorPath n true) view
  let (o,c) ← RingMonoalkeneReport.Exocyclic.strictReferences? m 1 0
  return ⟨⟨0,1,start n false,start n true,o,c⟩,2,n+5,a,b⟩

theorem frame_total (n : Nat) (once high s : Bool) :
    frame? n once high s = some ⟨axis n,2,n+5,atomOrder n false (incomingWins once high s),
      atomOrder n true (incomingWins once high s)⟩ := by
  obtain ⟨t,ht,l⟩ := order n once high s false
  obtain ⟨u,hu,r⟩ := order n once high s true
  rw [ht] at hu; cases hu
  simp [frame?,ht,l,r,(PartnerBondReference.references n once high).1,axis]

def outcome? (n : Nat) (once high s : Bool) (g : Geometry) :=
  (frame? n once high s).bind (fun f => f.outcome? g)

/-- On every coordinate map the two donor hands are opposite when defined.
One measured hand and one measured alkene face suffice for the whole frame. -/
theorem parity (n : Nat) (once high s : Bool) (g : Geometry) :
    outcome? n once high s g = (do
      let h ← PartnerDonorHand.hand? n once high s false g
      let face ← (axis n).measure g
      return .enantiomorphicDoubleBond (if (h == .R) == face then .seqCis else .seqTrans)) := by
  have other := PartnerDonorHand.other_route n once high s g
  rw [PartnerDonorHand.frame,PartnerDonorHand.frame] at other
  simp only [outcome?,frame_total,Option.bind_some,SharedHandFrame.outcome?,other,PartnerDonorHand.frame]
  cases readback? g (atomOrder n false (incomingWins once high s)) with
  | none => rfl
  | some hand => cases hand <;> rfl

/-- Exchanging F and Br flips every defined bond-frame descriptor exactly
under matched copy treatment, and preserves undefined readings. -/
theorem halogen_exchange (n : Nat) (once s : Bool) (g : Geometry) :
    outcome? n once false s g = (if s == once then
      (outcome? n once true s g).map RingMonoalkeneReport.Exocyclic.reflectBondOutcome
      else outcome? n once true s g) := by
  rw [parity,parity,PartnerDonorHand.halogen_swap]
  cases once <;> cases s <;> cases PartnerDonorHand.hand? n _ true _ false g <;>
    first | rfl | (rename_i h; cases h <;> cases (axis n).measure g <;> first | rfl | (rename_i b; cases b <;> rfl))

/-- Compare the two copy treatments on the very same molecular graph. They
agree for every geometry when the placement bit equals the scaffold bit.
Otherwise they exchange the two sequence descriptors on every defined read. -/
theorem copy_treatments (n : Nat) (once high : Bool) (g : Geometry) :
    outcome? n once high true g = (if high == once then outcome? n once high false g
      else (outcome? n once high false g).map RingMonoalkeneReport.Exocyclic.reflectBondOutcome) := by
  simp only [parity,PartnerDonorHand.frame]
  have swap := LocalizedMarkedTerminalGaugeSwap.readback_swap12 g
    (PartnerDonorBranches.tether n) (PartnerDonorBranches.incoming n false)
    (PartnerDonorBranches.incoming n true) (8*n+35)
  cases once <;> cases high <;> first | rfl | skip
  all_goals
    dsimp [incomingWins,atomOrder]
    simp only [Bool.not_false]
    rw [swap]
    cases readback? g [PartnerDonorBranches.tether n,PartnerDonorBranches.incoming n false,
      PartnerDonorBranches.incoming n true,8*n+35] with
    | none => rfl
    | some h => cases h <;> cases (axis n).measure g <;> first | rfl | (rename_i b; cases b <;> rfl)

end PartnerBondFrame
assert_kernel_only PartnerBondFrame.frame_total
assert_kernel_only PartnerBondFrame.parity
assert_kernel_only PartnerBondFrame.halogen_exchange
assert_kernel_only PartnerBondFrame.copy_treatments
