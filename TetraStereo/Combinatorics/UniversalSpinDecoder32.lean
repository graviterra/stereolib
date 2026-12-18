import TetraStereo.Combinatorics.UniversalSpinBlocks

/-!
# The concrete 32+32 decoder for eight spin sites

The numbers below are exactly the vertex labels in
`validation/check_spin_seam.py`. In each of the ten nonsymmetric moving
blocks the right fiber is the left fiber of the adjacent block.
The zero mark has no fixed edge.
-/

namespace TetraStereo.Combinatorics.SpinReturn.Lattice
noncomputable section

namespace Decoder32

abbrev Label := Block (Fin 8) (Fin 4)
def phys (i : Fin 8) : Label := .inl (.inl i)
def pad (i : Fin 4) : Label := .inl (.inr i)

/-- Left vertex to block, indexed in order from 0 through 31. -/
def left : Fin 32 → Label :=
  ![phys 0, .inr true, .inr true, .inr false,
    phys 1, phys 2, phys 2, phys 3,
    phys 1, phys 3, phys 4, phys 6,
    phys 1, phys 3, pad 0, pad 2,
    phys 4, phys 5, phys 5, phys 6,
    phys 7, pad 0, phys 7, pad 2,
    pad 1, phys 5, phys 7, pad 3,
    pad 1, pad 3, pad 3, pad 1]

def transpose : Label → Label :=
  Sum.elim (Sum.elim ![phys 0,phys 1,phys 3,phys 2,phys 5,phys 4,phys 7,phys 6]
    ![pad 1,pad 0,pad 3,pad 2]) (fun b => .inr (!b))

def right (x : Fin 32) := transpose (left x)

/-- Roots of the double stars and the endpoints of rewired edges.
Reserve blocks have no rewired edge. Their representative is the root. -/
def hub : Label → Fin 32 :=
  Sum.elim (Sum.elim ![0,4,5,7,10,17,11,20] ![14,24,15,27]) (fun b => if b then 1 else 3)

def mark : Label → Fin 32 :=
  Sum.elim (Sum.elim ![0,8,6,9,16,18,19,22] ![21,28,23,29]) (fun b => if b then 1 else 3)

theorem hub_left (t : Label) : left (hub t) = t := by
  rcases t with (i|j)|b
  · revert i; decide
  · revert j; decide
  · revert b; decide

theorem mark_left (t : Label) : left (mark t) = t := by
  rcases t with (i|j)|b
  · revert i; decide
  · revert j; decide
  · revert b; decide

theorem transpose_twice (t : Label) : transpose (transpose t) = t := by
  rcases t with (i|j)|b
  · revert i; decide
  · revert j; decide
  · revert b; decide

theorem hub_right (t : Label) : right (hub (transpose t)) = t := by
  rw [right, hub_left, transpose_twice]

theorem mark_right (t : Label) : right (mark (transpose t)) = t := by
  rw [right, mark_left, transpose_twice]

/-- The unrewired trees. The two zero vertices have only the movable edge. -/
def trees (x y : Fin 32) : Prop :=
  left x = right y ∧ left x ≠ phys 0 ∧
    (x = hub (left x) ∨ y = hub (transpose (right y)))


theorem left_sum (t : Bool → ZMod 2) :
    (∑ x, reserve t (left x)) = t false := by
  have form : t = fun b => if b then t true else t false := by
    funext b; cases b <;> rfl
  rw [form]
  exact (by decide : ∀ y z : ZMod 2, (∑ x, reserve
    (fun b => if b then y else z) (left x)) = z) (t true) (t false)

theorem right_sum (t : Bool → ZMod 2) :
    (∑ y, reserve t (right y)) = t true := by
  have form : t = fun b => if b then t true else t false := by
    funext b; cases b <;> rfl
  rw [form]
  exact (by decide : ∀ y z : ZMod 2, (∑ x, reserve
    (fun b => if b then y else z) (right x)) = y) (t true) (t false)

end Decoder32
open Decoder32

def decoder32 : Blocks (Fin 8) (Fin 4) (Fin 32) (Fin 32) where
  left := left
  right := right
  markL := mark
  markR := fun t => mark (transpose t)
  labL := mark_left
  labR := mark_right
  fixed := trees
  within _ _ h := h.1
  missing t := t = phys 0
  unique _ _ h k := h.trans k.symm
  keep _ h := nomatch h
  soleL := by decide
  soleR := by decide
  stars t ht := by
    refine ⟨hub t,hub (transpose t),?_,?_,?_⟩
    · simp only [trees,hub_left,hub_right,Ne,ht,not_false_eq_true,or_self,and_self]
    · intro x hx
      simp only [trees,hub_right,hx,Ne,ht,not_false_eq_true,or_true,and_self]
    · intro y hy
      simp only [trees,hub_left,hy,Ne,ht,not_false_eq_true,true_or,and_self]
  parityL := left_sum
  parityR := right_sum

assert_kernel_only decoder32

end
end TetraStereo.Combinatorics.SpinReturn.Lattice
