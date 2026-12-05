import TetraStereo.Engine.RingTransitivePolicy
import OutwardEtherReturn

namespace TransitiveEtherPairs
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAuxiliaryClosureChoice
open RingMixedPolicyReport RingMixedPolicySearch RingMixedPolicySearch.Program
open private ether from OutwardEtherReturn
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

/-- The two ether arms have different ring sizes. At the retained focuses
the ring copy returns to its own entry oxygen. -/
private def model : RawMolecule := Id.run do
  let arms := [ether 1,ether 2]
  let base := 3+(ether 1).atomCount
  let shift := fun (m : RawMolecule) (n : Nat) => m.bonds.map fun b =>
    ({b with source := n+b.source,target := n+b.target} : RawBond)
  return {
    atoms := ([.C,.F,.H] : List Element).map AtomSpec.aliphatic ++ arms.flatMap
      (fun m => m.atoms.set 0 {element := .O,charge := 1})
    bonds := ([1,2,3,base].map fun a => ⟨0,a,.single⟩) ++ shift (ether 1) 3 ++ shift (ether 2) base }

private def arm (base f : Nat) :=
  pair model 0 (base :: (List.range f).map (fun j => base+j+1)) .auxiliary (base+f+1) (base+f+2)

private def joint := (arm 3 1).bind fun x => (arm 13 2).bind fun y => Program.done (x,y)

private def geometry : SpatialConfiguration :=
  ⟨(List.range model.atomCount).map fun i => ⟨i,i*i,i*i*i⟩⟩

private def bothHands := (hand model geometry 0 [3,4] .auxiliary).bind fun x =>
  (hand model geometry 0 [13,14,15] .auxiliary).bind fun y => Program.done (x,y)

private def pairValues {α : Type} (x y : α) :=
  [(some x,some x),(some y,some x),(some y,some y)]

theorem ligand_orders : RingTransitivePolicy.outcomes joint = pairValues Ordering.lt .gt := by
  decide +kernel

theorem lawful_hands : RingTransitivePolicy.outcomes bothHands = pairValues RS.S .R := by
  decide +kernel

private def rawHand (p : RingMixedPrecedence.Policy) (path : List Nat) :=
  (RingMixedLigandOrder.policyRanks? p model 0 path .auxiliary).bind
    (LocalizedGenericMarkedRecalculation.readback? (fun i => geometry.positions[i]?))

theorem hand_characterization (x y : Option RS) :
    (∃ p, Std.TransCmp (RingMixedPrecedence.slot p) ∧ (rawHand p [3,4],rawHand p [13,14,15]) = (x,y)) ↔
      (x,y) ∈ pairValues RS.S .R := by
  have same (p : RingMixedPrecedence.Policy) :
      bothHands.run p = (rawHand p [3,4],rawHand p [13,14,15]) := by
    simp only [bothHands,hand,run_bind,run_feed,run_ranks,Program.run,rawHand]
  simp_rw [← same]
  rw [← RingTransitivePolicy.outcomes_exact,lawful_hands]

theorem crosses_four : (RingTransitivePolicy.conflict? [((1,0),.gt),((0,1),.lt)]).isSome = true := by
  decide +kernel

theorem tie_conflict : (RingTransitivePolicy.conflict? [((1,2),.eq),((2,2),.eq)]).isSome = true := by
  decide +kernel

#eval show IO Unit from do
  let leaves := joint.leaves []
  unless model.atomCount == 26 && leaves.length == 9 &&
      (leaves.filter fun (_,w) => (RingTransitivePolicy.conflict? w).isNone).length == 5 do
    throw (IO.userError "unexpected graph size or number of realizable transcripts")
  let raw := bothHands.outcomes
  let legal := RingTransitivePolicy.outcomes bothHands
  unless raw == [(some .S,some .S),(some .S,some .R),(some .R,some .S),(some .R,some .R)] &&
      legal == pairValues .S .R do throw (IO.userError "unexpected joint hand set")
  IO.println s!"unrestricted hands {repr raw}"
  IO.println s!"transitive hands {repr legal}"
  for (orders,w) in leaves do
    IO.println s!"ligands {repr orders} observations {repr w} conflict {repr (RingTransitivePolicy.conflict? w)}"

end TransitiveEtherPairs
assert_kernel_only TransitiveEtherPairs.ligand_orders
assert_kernel_only TransitiveEtherPairs.hand_characterization
