import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import TetraStereo.KernelOnly

/-! # The four-point obstruction for a binary plane

An odd sum on the plane means that the two parallel pairs in any
direction have different label sums. Consequently two occupied sites on
one side exclude two sites on the opposite side. The two sides are
separate copies of the plane and may overlap in plane coordinates.
-/

namespace TetraStereo.Combinatorics.ContactTetrad

open Finset

variable {P H : Type*} [AddCommGroup P] [Fintype P] [AddCommGroup H]
  {f g h : P → H} {A B : Finset P}

def Compatible (f : P → H) (A B : Finset P) (g h : P → H) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, g a + h b = f (a + b)

def Violation (f : P → H) (A : Finset P) (g : P → H) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧
    ∃ p q : P, p ≠ q ∧ p + q = a + b ∧ g a + g b ≠ f p + f q

section Plane

variable (binary : ∀ p : P, p + p = 0) (bits : ∀ y : H, y + y = 0)
  (size : Fintype.card P = 4) (odd : ∑ p, f p ≠ 0)

include binary bits size odd

/-- For any prescribed sum and any nontrivial direction there are
two distinct shifts of the pair with a different sum. -/
theorem two_bad_shifts {a b : P} (ne : a ≠ b) (z : H) :
    ∃ r s : P, r ≠ s ∧ z ≠ f (a+r) + f (b+r) ∧ z ≠ f (a+s) + f (b+s) := by
  classical
  have ab : a + b ≠ 0 := fun e => ne (add_right_cancel (e.trans (binary b).symm))
  have swap (x y : P) : x + (x + y) = y := by rw [← add_assoc, binary, zero_add]
  have diff : ∃ r : P, z ≠ f (a+r) + f (b+r) := by
    by_cases good : z = f a + f b
    · have room : ¬ (univ : Finset P) ⊆ {0,a+b} := by
        intro sub
        have le := (card_le_card sub).trans card_le_two
        rw [card_univ,size] at le
        omega
      obtain ⟨r,_,hr⟩ := not_subset.mp room
      simp only [mem_insert,mem_singleton,not_or] at hr
      have ar : a ≠ a+r := fun e => hr.1 (add_left_cancel (e.symm.trans (add_zero a).symm))
      have br : b ≠ b+r := fun e => hr.1 (add_left_cancel (e.symm.trans (add_zero b).symm))
      have cross : a ≠ b+r := by
        intro e
        exact hr.2 (by rw [e,add_comm (b+r),swap])
      have other : b ≠ a+r := by
        intro e
        exact hr.2 (by rw [e,swap])
      have diag : a+r ≠ b+r := fun e => ne (add_right_cancel e)
      have all : ({a,b,a+r,b+r} : Finset P) = univ := by
        apply eq_of_subset_of_card_le (subset_univ _)
        simp [card_insert_of_notMem, size, ne, ar, br, cross, other, diag]
      refine ⟨r,fun bad => odd ?_⟩
      rw [← all]
      simp only [sum_insert (show a ∉ ({b,a+r,b+r} : Finset P) by simp [ne, ar, cross]),
        sum_insert (show b ∉ ({a+r,b+r} : Finset P) by simp [br, other]),
        sum_insert (show a+r ∉ ({b+r} : Finset P) by simp [diag]), sum_singleton]
      rw [← bad, ← add_assoc, ← good, bits]
    · exact ⟨0, by simpa using good⟩
  obtain ⟨r,bad⟩ := diff
  refine ⟨r,a+b+r,fun e => ab (add_right_cancel (e.symm.trans (zero_add r).symm)),bad,?_⟩
  rw [← add_assoc, ← add_assoc b, swap, add_comm a b, swap, add_comm (f (b+r))]
  exact bad

/-- Every same-side pair participates in a violation with two distinct
points of the reference plane. -/
theorem violating_pair (g : P → H) {a b : P} (ne : a ≠ b) :
    ∃ p q : P, p ≠ q ∧ p + q = a + b ∧ g a + g b ≠ f p + f q := by
  obtain ⟨r,_,_,bad,_⟩ := two_bad_shifts binary bits size odd ne (g a + g b)
  exact ⟨a+r,b+r,fun e => ne (add_right_cancel e),
    by rw [add_add_add_comm,binary,add_zero],bad⟩

/-- No cross-side condition is required for this conclusion. -/
theorem three_sites (A B : Finset P) (g h : P → H) (many : 3 ≤ A.card + B.card) :
    Violation f A g ∨ Violation f B h := by
  by_cases big : 1 < A.card
  · obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp big
    exact .inl ⟨a,ha,b,hb,ne,violating_pair binary bits size odd g ne⟩
  · obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < B.card by omega)
    exact .inr ⟨a,ha,b,hb,ne,violating_pair binary bits size odd h ne⟩

/-- Two sites on one side leave at most two on the opposite side. -/
theorem other_side (ok : Compatible f A B g h) (pair : 1 < A.card) : B.card ≤ 2 := by
  classical
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp pair
  have forced (r) (hr : r ∈ B) : g a + g b = f (a+r) + f (b+r) := by
    rw [← ok a ha r hr, ← ok b hb r hr, add_add_add_comm, bits, add_zero]
  obtain ⟨r,s,rs,badr,bads⟩ := two_bad_shifts binary bits size odd ne (g a + g b)
  have dis : Disjoint B ({r,s} : Finset P) := by
    apply disjoint_left.mpr
    intro x hx hx'
    rcases mem_insert.mp hx' with rfl | hx'
    · exact badr (forced _ hx)
    · exact bads (forced _ ((mem_singleton.mp hx') ▸ hx))
  have le := card_le_univ (B ∪ {r,s})
  rw [card_union_of_disjoint dis, card_pair rs, size] at le
  omega

/-- The extremal five-site pattern consists of a singleton and a full
plane, in either order. -/
theorem capacity (ok : Compatible f A B g h) :
    A.card + B.card ≤ 5 ∧ (A.card + B.card = 5 →
      (A.card = 1 ∧ B.card = 4) ∨ (A.card = 4 ∧ B.card = 1)) := by
  have reverse : Compatible f B A h g := fun b hb a ha => by
    rw [add_comm,ok a ha b hb,add_comm a b]
  have ab := other_side binary bits size odd ok
  have ba := other_side binary bits size odd reverse
  have a := card_le_univ A
  have b := card_le_univ B
  omega

end Plane

assert_kernel_only TetraStereo.Combinatorics.ContactTetrad.two_bad_shifts
assert_kernel_only TetraStereo.Combinatorics.ContactTetrad.violating_pair
assert_kernel_only TetraStereo.Combinatorics.ContactTetrad.three_sites
assert_kernel_only TetraStereo.Combinatorics.ContactTetrad.other_side
assert_kernel_only TetraStereo.Combinatorics.ContactTetrad.capacity

end TetraStereo.Combinatorics.ContactTetrad
