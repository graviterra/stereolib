import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # Weighted centers of a partition into subcubes

The local condition on the fixed coordinates says that flipping a free
coordinate leaves the fixed set unchanged. This holds for the cell containing
a point in any subcube partition. A coordinate used by at least one cell
has twice its absolute weight bounded by the range of the cell sums.
-/

namespace TetraStereo.Combinatorics.ContactCellDiameter

open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I]

abbrev Vertex (I : Type*) := I → Bool
abbrev Mask (I : Type*) := Vertex I → I → Bool

def flip (i : I) : Equiv.Perm (Vertex I) where
  toFun x j := if j = i then !x j else x j
  invFun x j := if j = i then !x j else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

def Stable (a : Mask I) : Prop :=
  ∀ x i, a x i = false → a (flip i x) = a x

def sign (i : I) (x : Vertex I) : ℤ := if x i then 1 else -1

def coord (a : Mask I) (i : I) (x : Vertex I) : ℤ :=
  if a x i then sign i x else 0

def center (a : Mask I) (w : I → ℤ) (x : Vertex I) : ℤ :=
  ∑ j, w j * coord a j x

private theorem cancel (i : I) (f : Vertex I → ℤ)
    (h : ∀ x, f (flip i x) = - f x) : ∑ x, f x = 0 := by
  have ht : ∑ x, f (flip i x) = ∑ x, f x :=
    Fintype.sum_equiv (flip i) _ f fun _ => rfl
  simp_rw [h, sum_neg_distrib] at ht
  omega

omit [Fintype I] in
private theorem flipped (i : I) (x : Vertex I) :
    sign i (flip i x) = -sign i x := by
  cases h : x i <;> simp [sign, flip, h]

omit [Fintype I] in
private theorem elsewhere {i j : I} (h : j ≠ i) (x : Vertex I) :
    sign j (flip i x) = sign j x := by simp [sign, flip, h]

private theorem free_sum {a : Mask I} (ha : Stable a) (i : I) (f : Vertex I → ℤ)
    (hf : ∀ x, a x i = false → f (flip i x) = f x) :
    ∑ x, coord a i x * f x = ∑ x, sign i x * f x := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  apply cancel i
  intro x
  have inv : flip i (flip i x) = x := (flip i).symm_apply_apply x
  cases e : a x i with
  | false => simp [coord, ha x i e, e, hf x e, flipped]
  | true =>
    have e' : a (flip i x) i = true := by
      cases he : a (flip i x) i with
      | true => rfl
      | false =>
        have bad := ha (flip i x) i he
        rw [inv] at bad
        simp [bad, he] at e
    simp [coord,e,e']

theorem zero_mean {a : Mask I} (ha : Stable a) (i : I) :
    ∑ x, coord a i x = 0 := by
  simpa using (free_sum ha i (fun _ => 1) (fun _ _ => rfl)).trans
    (by simpa using cancel i (sign i) (flipped i))

theorem orthogonal {a : Mask I} (ha : Stable a) {i j : I} (h : i ≠ j) :
    ∑ x, coord a i x * coord a j x = 0 := by
  rw [free_sum ha i (coord a j) (fun x e => by simp [coord, ha x i e, elsewhere h.symm])]
  simp_rw [mul_comm (sign i _)]
  rw [free_sum ha j (sign i) (fun x _ => elsewhere h x)]
  apply cancel i
  intro x
  simp [flipped, elsewhere h.symm]

theorem recover {a : Mask I} (ha : Stable a) (i : I) (w : I → ℤ) :
    ∑ x, center a w x * coord a i x = w i * ∑ x, coord a i x ^ 2 := by
  simp only [center, sum_mul, mul_assoc]
  rw [sum_comm, sum_eq_single i]
  · simp_rw [sq, mul_sum]
  · intro j _ h
    rw [← mul_sum, orthogonal ha h, mul_zero]
  · simp

theorem diameter {a : Mask I} (ha : Stable a) (i : I) (w : I → ℤ)
    (used : ∃ x, a x i = true) (lo hi : ℤ)
    (bounds : ∀ x, lo ≤ center a w x ∧ center a w x ≤ hi) :
    2 * |w i| ≤ hi - lo := by
  let mass := ∑ x, coord a i x ^ 2
  have pos : 0 < mass := by
    obtain ⟨x,h⟩ := used
    apply sum_pos' (fun _ _ => sq_nonneg _)
    exact ⟨x,mem_univ _,by cases e : x i <;> simp [coord,h,sign,e]⟩
  have bound (s : ℤ) (hs : s = 1 ∨ s = -1) :
      2 * (s * w i) ≤ hi - lo := by
    have step (x : Vertex I) :
        (2*s) * (center a w x * coord a i x) - (s*(hi+lo)) * coord a i x ≤
        (hi-lo) * coord a i x ^ 2 := by
      obtain ⟨h₁,h₂⟩ := bounds x
      have tr : coord a i x = 0 ∨ coord a i x = 1 ∨ coord a i x = -1 := by
        cases e : a x i <;> cases f : x i <;> simp [coord,sign,e,f]
      rcases hs with rfl | rfl <;> rcases tr with ht | ht | ht <;> rw [ht] <;> linarith
    have total := sum_le_sum (s := univ) (fun x _ => step x)
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, zero_mean ha,
      recover ha, mul_zero, sub_zero] at total
    apply le_of_mul_le_mul_right _ pos
    dsimp [mass]
    convert total using 1
    ring
  rcases le_total 0 (w i) with hp | hn
  · rw [abs_of_nonneg hp]
    simpa using bound 1 (.inl rfl)
  · rw [abs_of_nonpos hn]
    simpa using bound (-1) (.inr rfl)

end
end TetraStereo.Combinatorics.ContactCellDiameter

assert_kernel_only TetraStereo.Combinatorics.ContactCellDiameter.zero_mean
assert_kernel_only TetraStereo.Combinatorics.ContactCellDiameter.orthogonal
assert_kernel_only TetraStereo.Combinatorics.ContactCellDiameter.recover
assert_kernel_only TetraStereo.Combinatorics.ContactCellDiameter.diameter
