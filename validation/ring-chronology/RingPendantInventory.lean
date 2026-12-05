import CyclicOximeFourSides
import CyclicOximeImineProjection

namespace RingPendantInventory
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCoreCopies RingReturnWalk RingReturnItinerary
open CyclicOximeOccurrenceStem CyclicOximeTerminalInventory
open private singles from PartnerDonorBranches
open private source children from TetraStereo.Engine.RingAlkeneAuxiliary
open private tree_root from TetraStereo.Engine.RingRawForkExchange
open private all_sources from TetraStereo.Engine.RingValenceLeaves
open private reorder single_origin tag hydrogen_leaf from RingReturnWalk
open private child_tree from TetraStereo.Engine.RingInteriorCarbonRanks

/-- A single-bonded end carbon has the physical child labels even when a
child is a ring duplicate. Nothing beyond these children is required. -/
theorem tip_inventory {m p u g ys zs} (built : occurrenceTree? m g p = some u)
    (real : p.provenance = .realAtom) (away : p.atom ∉ p.parent :: ys)
    (bonds : (PartnerDonorBranches.inventory m p.atom).Perm (singles (p.parent :: ys)))
    (labels : (ys.map m.atomZAt).Perm zs) (descending : zs.Pairwise (· ≥ ·)) :
    Inventory m u zs := by
  have perm := single_children (by simp [CanonicalBranchNode.forcedLeaf,real]) away bonds
  rw [← all_sources built] at perm
  refine ⟨?_,?_,descending⟩
  · intro c hc
    obtain ⟨id,_,eqn⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map_of_mem (f := source) hc))
    exact tag eqn.symm (single_origin ..) (by simp [charge,← eqn])
  · have mapped := perm.map (fun n => m.atomZAt n.atom)
    exact (show ((children u).map (charge m)).Perm (ys.map m.atomZAt) by
      simpa [charge,List.map_map,Function.comp_def] using mapped).trans labels

/-- Follow an arbitrary single-bonded pendant up to its first nominated
tip. Only the traversed carbons, including the tip, must stay fresh. -/
theorem pendant {m p xs last ys zs u g}
    (arm : Arm m p.atom xs last) (simple : xs.Nodup)
    (away : ∀ a ∈ xs, a ∉ p.history) (endFresh : last ∉ xs ∧ last ∉ p.history)
    (noSelf : last ∉ (through p xs).atom :: ys)
    (bonds : (PartnerDonorBranches.inventory m last).Perm (singles ((through p xs).atom :: ys)))
    (labels : (ys.map m.atomZAt).Perm zs) (descending : zs.Pairwise (· ≥ ·))
    (built : occurrenceTree? m g (nextNode p (xs.headD last)) = some u) :
    ∃ tip, Path m xs.length u tip ∧ Inventory m tip zs := by
  obtain ⟨v,sp,src⟩ := lift (walk arm simple away) built
  have len : (xs.tail ++ (if xs.isEmpty then [] else [last])).length = xs.length := by cases xs <;> simp
  rw [len] at sp
  obtain ⟨f,bt⟩ := terminal_tree sp built
  rw [src] at bt
  exact ⟨v,sp,tip_inventory bt (fresh endFresh) noSelf bonds labels descending⟩

/-- The three untraversed children of a singly bonded donor in the same
generated tree, including the terminal hydrogen. -/
theorem junction {m p u g b q h} (built : occurrenceTree? m g p = some u)
    (real : p.provenance = .realAtom) (away : p.atom ∉ [p.parent,b,q,h])
    (bonds : (PartnerDonorBranches.inventory m p.atom).Perm (singles [p.parent,b,q,h]))
    (z : m.atomZAt h = 1) (leaf : PartnerDonorBranches.inventory m h = [(p.atom,1)]) :
    ∃ B Q H f g', (children u).Perm [B,Q,H] ∧
      occurrenceTree? m f (nextNode p b) = some B ∧ occurrenceTree? m g' (nextNode p q) = some Q ∧
      source H = nextNode p h ∧ HLeaf m H := by
  have can := single_children (xs := [b,q,h]) (by simp [CanonicalBranchNode.forcedLeaf,real]) away bonds
  obtain ⟨kids,order,eqn⟩ := reorder source (xs := children u) (ys := [nextNode p b,nextNode p q,nextNode p h])
    (by rw [all_sources built]; exact can)
  simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at eqn
  obtain ⟨B,_,rfl,sb,Q,_,rfl,sq,H,_,rfl,sh,rfl⟩ := eqn
  obtain ⟨fb,_,bb⟩ := child_tree built (order.mem_iff.mpr (by simp : B ∈ [B,Q,H]))
  obtain ⟨fq,_,bq⟩ := child_tree built (order.mem_iff.mpr (by simp : Q ∈ [B,Q,H]))
  obtain ⟨_,_,bh⟩ := child_tree built (order.mem_iff.mpr (by simp : H ∈ [B,Q,H]))
  exact ⟨B,Q,H,fb,fq,order,sb ▸ bb,sq ▸ bq,sh,hydrogen_leaf bh sh z (by intro eq; apply away; simp [eq]) leaf⟩

end RingPendantInventory
assert_kernel_only RingPendantInventory.pendant
assert_kernel_only RingPendantInventory.junction
