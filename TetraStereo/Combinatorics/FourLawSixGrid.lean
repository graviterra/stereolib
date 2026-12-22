import TetraStereo.KernelOnly
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! A binary Laurent polynomial on two rotations of a six-cycle. -/

namespace TetraStereo.Four.SixGrid

open Polynomial Finset
noncomputable section

variable {K : Type*} [Field K]

/-- Clearing the denominator of a binary Laurent polynomial of bandwidth two
gives a polynomial taking values zero and the square of its argument. -/
def BinaryAt (P : K[X]) (x : K) : Prop := P.eval x = 0 ∨ P.eval x = x ^ 2

/-- Nine distinct samples suffice, over any field. -/
theorem nine_samples {P : K[X]} (hp : P.natDegree ≤ 4) (S : Finset K)
    (hs : 8 < S.card) (hb : ∀ x ∈ S, BinaryAt P x) :
    P = 0 ∨ P = X ^ 2 := by
  have hq : (P - X ^ 2).natDegree ≤ 4 :=
    natDegree_sub_le_of_le hp (show (X ^ 2 : K[X]).natDegree ≤ 4 by
      rw [natDegree_X_pow]
      decide)
  have hz : P * (P - X ^ 2) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S ?_
      (lt_of_le_of_lt (natDegree_mul_le_of_le hp hq) hs)
    intro x hx
    rw [eval_mul, eval_sub, eval_pow, eval_X]
    rcases hb x hx with h | h
    · rw [h, zero_mul]
    · rw [h, sub_self, mul_zero]
  exact (mul_eq_zero.mp hz).imp_right sub_eq_zero.mp

/-- A nonconstant binary six-cycle represented by a Laurent polynomial
of bandwidth two admits only sixth roots as binary rotations. -/
theorem sixth_root {P : K[X]} (hp : P.natDegree ≤ 4)
    {w z : K} (hw : IsPrimitiveRoot w 6) (hz : z ≠ 0)
    (left : ∀ i : ℕ, i < 6 → BinaryAt P (w ^ i))
    (right : ∀ i : ℕ, i < 6 → BinaryAt P (z * w ^ i))
    (nonzero : P ≠ 0) (notone : P ≠ X ^ 2) :
    z ^ 6 = 1 := by
  classical
  by_contra bad
  let S := (range 6).image (fun i => w ^ i)
  let T := (range 6).image (fun i => z * w ^ i)
  have cs : S.card = 6 := by
    unfold S
    rw [card_image_of_injOn, card_range]
    intro i hi j hj e
    exact hw.pow_inj (mem_range.mp hi) (mem_range.mp hj) e
  have ct : T.card = 6 := by
    unfold T
    rw [card_image_of_injOn, card_range]
    intro i hi j hj e
    exact hw.pow_inj (mem_range.mp hi) (mem_range.mp hj) (mul_left_cancel₀ hz e)
  have dis : Disjoint S T := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, e⟩ := mem_image.mp hy
    apply bad
    have hi : (w ^ i) ^ 6 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow]
    have hj : (w ^ j) ^ 6 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow]
    have he := congrArg (fun t : K => t ^ 6) e
    simpa only [mul_pow, hi, hj, mul_one] using he
  have many : 8 < (S ∪ T).card := by
    rw [card_union_of_disjoint dis, cs, ct]
    decide
  refine (nine_samples hp (S ∪ T) many ?_).elim nonzero notone
  intro x hx
  rcases mem_union.mp hx with hs | ht
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
    exact left i (mem_range.mp hi)
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    exact right i (mem_range.mp hi)

assert_kernel_only nine_samples
assert_kernel_only sixth_root
#print axioms nine_samples
#print axioms sixth_root

end
end TetraStereo.Four.SixGrid
