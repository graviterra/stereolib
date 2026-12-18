import TetraStereo.Combinatorics.UniversalSpinDecoder32
import TetraStereo.Combinatorics.UniversalSpinCoordinates

/-!
The concrete 32+32 graph has 49 fixed edges and 12 disjoint movable
edges for every choice of the eight-site permutation.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Lattice.Decoder32
open Finset Equiv

abbrev Marks := Fin 8 ⊕ Fin 4
abbrev Pair := Fin 32 × Fin 32

def fixedPairs : Finset Pair :=
  univ.filter (fun z => left z.1 = right z.2 ∧ left z.1 ≠ phys 0 ∧
    (z.1 = hub (left z.1) ∨ z.2 = hub (transpose (right z.2))))

theorem count_trees : fixedPairs.card = 49 := by decide +kernel

def wire (g : Perm (Fin 8)) (i : Marks) : Pair :=
  (mark (.inl i), mark (transpose (.inl (Blocks.move (Fin 4) g i))))

theorem wire_inj (g : Perm (Fin 8)) : Function.Injective (wire g) := by
  intro i j h
  have he := congrArg (fun p => left p.1) h
  simp only [wire,mark_left,Sum.inl.injEq] at he
  exact he

theorem wire_free (i : Marks) :
    ¬trees (mark (.inl i)) (mark (transpose (.inl i))) := by
  unfold trees
  rcases i with i|j
  · revert i; decide
  · revert j; decide

theorem wire_disjoint (g : Perm (Fin 8)) :
    Disjoint fixedPairs (univ.image (wire g)) := by
  rw [disjoint_left]
  intro a ha hi
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  have hw : trees (mark (.inl i)) (mark (transpose (.inl (Blocks.move (Fin 4) g i)))) :=
    (mem_filter.mp ha).2
  have e := hw.1
  rw [mark_left,mark_right] at e
  rw [← e] at hw
  exact wire_free i hw

theorem count_edges (g : Perm (Fin 8)) :
    Nat.card (Edge (decoder32.edges g)) = 61 := by
  have equiv : Edge (decoder32.edges g) ≃ ↥(fixedPairs ∪ univ.image (wire g)) := by
    refine Equiv.subtypeEquivRight ?_
    rintro ⟨x,y⟩
    rw [mem_union,mem_image,fixedPairs,mem_filter]
    simp only [mem_univ,true_and]
    change trees x y ∨ (∃ i, x = mark (.inl i) ∧ y = mark (transpose
      (.inl (Blocks.move (Fin 4) g i)))) ↔
        trees x y ∨ (∃ i, wire g i = (x,y))
    apply or_congr Iff.rfl
    refine exists_congr fun i => ?_
    rw [wire,Prod.mk.injEq]
    exact and_congr eq_comm eq_comm
  rw [Nat.card_congr equiv,Nat.card_eq_fintype_card,Fintype.card_coe,
    card_union_of_disjoint (wire_disjoint g),count_trees,
    card_image_of_injective _ (wire_inj g),card_univ]
  decide

theorem count_slots (g : Perm (Fin 8)) :
    Nat.card (Slot (decoder32.edges g)) = 124 := by
  simp [Slot, Nat.card_sum, Nat.card_prod, count_edges]

assert_kernel_only count_edges
assert_kernel_only count_slots
end TetraStereo.Combinatorics.SpinReturn.Lattice.Decoder32

