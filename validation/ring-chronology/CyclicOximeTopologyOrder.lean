import CyclicOximeFourSides

namespace CyclicOximeTopologyOrder
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingAlkeneAuxiliary RingCoreCopies
open CyclicOximeFourSides CyclicOximeOccurrenceStem CyclicOximeTerminalInventory CyclicOximeAuxiliaryRanks CyclicOximeSparseStem
open private source incidentAt? coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary

/-- Read just the cut, the methylene paths and the terminal atomic labels. -/
def frontier? (m : RawMolecule) (root : Nat) (path : List Nat) (view : Tree)
    (tip : Tip) (t k p a b h : Nat) (extra : List Nat) :
    Option (Frontier m root path view tip t k p a b h) := do
  let cut ← (incidentAt? path none view).attach
  let get := fun id => cut.val.find? (fun u => (source u).atom == id)
  let pend ← get p
  let live ← get a
  let dead ← get b
  let hyd ← get h
  let pt ← peel? m t pend
  let lt ← peel? m k live
  let dt ← peel? m k dead
  if ok : cut.val.Perm [pend,live,dead,hyd] ∧
      [pend,live,dead,hyd].map (fun u => (source u).atom) = [p,a,b,h] ∧
      Inventory m pt.val tip.labels ∧ Inventory m lt.val (7::extra) ∧ Inventory m dt.val [] ∧
      HLeaf m hyd ∧ ∀ u ∈ cut.val, (source u).provenance = .realAtom then
    return ⟨cut.val,pend,live,dead,hyd,pt.val,lt.val,dt.val,extra,cut.property,ok.1,ok.2.1,
      pt.property,lt.property,dt.property,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2.1,ok.2.2.2.2.2.2⟩
  else none

/-- Certify the consensus by topology alone. The executable never calls a
priority comparator, produces a constitutional key, or searches permutations
of ranked rays. -/
def certify? (m : RawMolecule) (root nitrogen : Nat) (path : List Nat)
    (tip : Tip) (t k p a b h : Nat) :
    Option (PLift (invariantDonorOrder? m root path [(root,nitrogen)] = some (ranked tip t k p a b h))) := do
  let core := [(root,nitrogen)]
  let site := path.getLast?.getD root
  if valid : m.localizedMancudeEdges = [] ∧ path.length ≤ m.atomCount ∧ m.atomZAt site = 6 ∧
      (m.writtenNeighbors site).Perm [p,a,b,h] ∧ RingSilentPair.Neighbors m site (m.writtenNeighbors site) then
    let tree ← (coreTree? m root core).attach
    let view := fun chosen => project (joins core) (joins chosen) tree.val
    let both ← frontier? m root path (view []) tip t k p a b h [7,6]
    let one ← frontier? m root path (view core) tip t k p a b h [6]
    return ⟨by
      apply consensus valid.1 valid.2.1 tree.property valid.2.2.1 valid.2.2.2.1 valid.2.2.2.2
      intro chosen sub
      change chosen.Sublist [(root,nitrogen)] at sub
      cases sub with
      | cons _ tail => cases tail; exact ⟨both⟩
      | cons₂ _ tail => cases tail; exact ⟨one⟩⟩
  else none

end CyclicOximeTopologyOrder
assert_kernel_only CyclicOximeTopologyOrder.certify?
