import TetraStereo.Combinatorics.UniversalMolClarSixDoubleFold

/-! # Sublists of the two movable probes and the fixed probes
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {n : ℕ} {a l h i j : Bool} {D A T U : Finset ℂ} {x y : ℂ}

def addIf (i : Bool) (x : ℂ) (S : Finset ℂ) := if i then insert x S else S

def list (A U : Finset ℂ) (i j : Bool) (x y : ℂ) :=
  addIf i x (addIf j y (A ∪ U.image root))

theorem add_swap (i j : Bool) (x y : ℂ) (A : Finset ℂ) :
    addIf i x (addIf j y A) = addIf j y (addIf i x A) := by
  cases i <;> cases j <;> simp [addIf,insert_comm]

theorem add_union (i : Bool) (x : ℂ) (A U : Finset ℂ) :
    addIf i x (A ∪ U) = addIf i x A ∪ U := by
  cases i
  · rfl
  exact (insert_union (s := A) (t := U) (a := x)).symm

theorem add_le (i : Bool) (x : ℂ) (A : Finset ℂ) :
    (addIf i x A).card ≤ A.card+i.toNat := by
  cases i
  · exact le_rfl
  exact card_insert_le _ _

theorem add_card (i : Bool) (u : x ∉ A) :
    (addIf i x A).card = A.card+i.toNat := by
  cases i
  · rfl
  exact card_insert_of_notMem u

theorem list_le (A U : Finset ℂ) (i j : Bool) (x y : ℂ) :
    (list A U i j x y).card ≤ A.card+U.card+i.toNat+j.toNat := by
  unfold list
  have a := add_le i x (addIf j y (A ∪ U.image root))
  have b := add_le j y (A ∪ U.image root)
  have c := card_union_le A (U.image root)
  have d : (U.image root).card ≤ U.card := card_image_le
  omega

theorem list_open (A U : Finset ℂ) (i j : Bool) (n : ℕ) (a l h : Bool) (y : ℂ) :
    IsOpen {x | Check n a l h (list A U i j x y)} := by
  cases i
  · by_cases p : Check n a l h (addIf j y (A ∪ U.image root))
    · simp [list,addIf] at p ⊢
    simp [list,addIf] at p ⊢
  exact extra_open _ _ _ _ _

theorem other_open (A U : Finset ℂ) (i j : Bool) (n : ℕ) (a l h : Bool) (x : ℂ) :
    IsOpen {y | Check n a l h (list A U i j x y)} := by
  have u (y : ℂ) : list A U i j x y = list A U j i y x := add_swap _ _ _ _ _
  simp only [u]
  exact list_open _ _ _ _ _ _ _ _ _

assert_kernel_only list_le
assert_kernel_only list_open
assert_kernel_only other_open
end
end TetraStereo.Clar.Six.Double
