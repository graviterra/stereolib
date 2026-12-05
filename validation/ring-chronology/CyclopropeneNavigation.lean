import TetraStereo.Engine.RingOccurrenceReachability

/-! Follow a real child across a ring double bond when a multiple-bond
duplicate with the very same atom number is also present. -/
namespace CyclopropeneNavigation
open TetraStereo.OneCenter TetraStereo.Engine
open private RingAlkeneAuxiliary.coreTree? RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children
  from TetraStereo.Engine.RingAlkeneAuxiliary

private def molecule : RawMolecule :=
  { atoms := (List.replicate 3 Element.C ++ List.replicate 4 Element.H).map AtomSpec.aliphatic
    bonds := ⟨0,1,.double⟩ :: ([(1,2),(2,0),(0,3),(1,4),(2,5),(2,6)] : List (Nat × Nat)).map
      fun (a,b) => ⟨a,b,.single⟩ }

private def probe? : Option (List RawMolecule.CanonicalNodeProvenance × List Nat × List Nat × Bool) := do
  let view ← RingAlkeneAuxiliary.coreTree? molecule 0 []
  let siblings := ((RingAlkeneAuxiliary.children view).map RingAlkeneAuxiliary.source).filter
    (fun (n : RawMolecule.CanonicalBranchNode) => n.atom == 1)
  let parent ← RingTwoSidedDonors.follow? [1,2] ⟨view,none⟩
  let [n] := ((RingAlkeneAuxiliary.children parent.tree).map RingAlkeneAuxiliary.source).filter
    (fun n => n.atom == 0) | none
  let .ringDuplicate d := n.provenance | none
  let o ← RingAuxiliaryClosureChoice.origin? view n d
  return (siblings.map (·.provenance), (RingAlkeneAuxiliary.source parent.tree).history.reverse,
    o.history.reverse, (RingTwoSidedDonors.follow? [1,2,0] ⟨view,none⟩).isSome)

theorem real_child_beside_bond_duplicate :
    probe? = some ([.realAtom,.multipleBondDuplicate 0],[0,1,2],[0],false) := by decide

end CyclopropeneNavigation
assert_kernel_only CyclopropeneNavigation.real_child_beside_bond_duplicate
