import TetraStereo.Engine.RingMixedPolicyReport
import OutwardEtherReturn

namespace MixedPolicyWorlds
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAuxiliaryClosureChoice
open RingMixedPolicyReport RingMixedPolicySearch.Program
open private ether from OutwardEtherReturn
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

/-- Two copies of the substituted cyclic ether attach to one fluorinated
carbon through oxonium centers. Each arm also carries one alkoxide. -/
private def twins (mass : Option Nat) : RawMolecule := Id.run do
  let ring := ether 1
  let offset := 3 + ring.atomCount
  let arm := fun isotope => ring.atoms.set 0 {element := .O, charge := 1, isotope? := isotope}
  let shift : Nat → List RawBond := fun n => ring.bonds.map fun b => {b with source := n+b.source, target := n+b.target}
  return {
    atoms := ([.C,.F,.H] : List Element).map AtomSpec.aliphatic ++ arm mass ++ arm none
    bonds := ([1,2,3,offset].map fun a => ⟨0,a,.single⟩) ++ shift 3 ++ shift offset }

private def other := 3 + (ether 1).atomCount
private def probe (mass : Option Nat) := pair (twins mass) 0 [] .construction 3 other
private def geom : SpatialConfiguration := ⟨(twins none).atoms.zipIdx.map fun (_,i) =>
  if i = 1 then ⟨1,1,1⟩ else if i = 3 then ⟨1,-1,-1⟩ else if i = other then ⟨-1,1,-1⟩
  else if i = 2 then ⟨-1,-1,1⟩ else ⟨0,0,0⟩⟩

theorem isotope_outcomes : (probe (some 18)).outcomes = [some .gt] := by decide +kernel

theorem isotope_all (p : RingMixedPrecedence.Policy) :
    RingMixedLigandOrder.under p (twins (some 18)) 0 [] .construction 3 other = some .gt := by
  have h := (pair_exact (twins (some 18)) 0 [] .construction 3 other _).mpr ⟨p,rfl⟩
  change _ ∈ (probe (some 18)).outcomes at h
  simpa only [isotope_outcomes,List.mem_singleton] using h

theorem unlabelled_outcomes : (probe none).outcomes = [some .eq] := by decide +kernel

theorem isotope_hand : (hand (twins (some 18)) geom 0 [] .construction).outcomes = [some .S] := by
  decide +kernel

theorem hand_all (p : RingMixedPrecedence.Policy) (metric : Metric) :
    ((RingMixedLigandOrder.policyRanks? p (twins (some 18)) 0 [] metric).bind
      (LocalizedGenericMarkedRecalculation.readback? (fun i => geom.positions[i]?))) = some .S := by
  have h := (hands_exact (twins (some 18)) geom 0 [] .construction _).mpr ⟨p,rfl⟩
  simp only [isotope_hand,List.mem_singleton] at h
  cases metric with
  | construction => exact h
  | auxiliary =>
    unfold RingMixedLigandOrder.policyRanks?
    rw [show RingMixedLigandOrder.under p (twins (some 18)) 0 [] .auxiliary =
        RingMixedLigandOrder.under p (twins (some 18)) 0 [] .construction from
        funext fun a => funext fun b => RingMixedPrimary.policy_root p _ 0 a b]
    exact h

#eval show IO Unit from do
  for mass in [some 18,none] do
    let m := twins mass
    let o := if mass.isSome then Ordering.gt else .eq
    let expected := [Ordering.lt,.eq,.gt].map fun v => (some o,[((1,4),v)])
    let order := mass.map fun _ => [1,3,other,2]
    unless RingMixedLigandOrder.certified m 0 [] .construction 3 other == none &&
        (probe mass).leaves [] == expected && (ranks m 0 [] .construction).outcomes == [order] &&
        (hand m geom 0 [] .construction).outcomes == [mass.map fun _ => RS.S] do
      throw (IO.userError "unexpected twin-arm transcript, priority, rank or hand")
    IO.println s!"mass={repr mass} other={other} old={repr (RingMixedLigandOrder.certified m 0 [] .construction 3 other)} paths={repr ((probe mass).leaves [])} ranks={repr ((ranks m 0 [] .construction).outcomes)} hand={repr ((hand m geom 0 [] .construction).outcomes)}"
  let expected := [Ordering.lt,.eq,.gt].map fun v =>
    (some (if v == .gt then Ordering.gt else .lt), [((1,2),v)])
  unless (pair (ether 1) 0 [1] .auxiliary 2 3).leaves [] == expected do
    throw (IO.userError "unexpected single-ether transcript")
  IO.println s!"single ether {repr ((pair (ether 1) 0 [1] .auxiliary 2 3).leaves [])}"

end MixedPolicyWorlds
assert_kernel_only MixedPolicyWorlds.hand_all
assert_kernel_only MixedPolicyWorlds.isotope_all
assert_kernel_only MixedPolicyWorlds.unlabelled_outcomes
