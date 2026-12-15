import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import TetraStereo.KernelOnly

/-! # Signs of real polynomials, with zero retained as a distinct value -/

namespace TetraStereo.Combinatorics.Universal

open Polynomial
noncomputable section

def sign (x : ℝ) : ℤ := if x < 0 then -1 else if 0 < x then 1 else 0

@[simp] theorem sign_zero : sign 0 = 0 := by simp [sign]
@[simp] theorem sign_one : sign 1 = 1 := by norm_num [sign]
theorem sign_neg {x : ℝ} (h : x < 0) : sign x = -1 := by simp [sign,h]
theorem sign_pos {x : ℝ} (h : 0 < x) : sign x = 1 := by simp [sign,h,not_lt.mpr h.le]
theorem sign_cases (x : ℝ) : sign x = -1 ∨ sign x = 0 ∨ sign x = 1 := by
  unfold sign; split_ifs <;> simp

theorem sign_mul (x y : ℝ) : sign (x*y) = sign x * sign y := by
  rcases lt_trichotomy x 0 with hx|hx|hx <;> rcases lt_trichotomy y 0 with hy|hy|hy
  · rw [sign_neg hx,sign_neg hy,sign_pos (mul_pos_of_neg_of_neg hx hy)]; norm_num
  · simp [hy]
  · rw [sign_neg hx,sign_pos hy,sign_neg (mul_neg_of_neg_of_pos hx hy)]; norm_num
  · simp [hx]
  · simp [hx]
  · simp [hx]
  · rw [sign_pos hx,sign_neg hy,sign_neg (mul_neg_of_pos_of_neg hx hy)]; norm_num
  · simp [hy]
  rw [sign_pos hx,sign_pos hy,sign_pos (mul_pos hx hy)]; norm_num

theorem sign_pow (x : ℝ) (n : ℕ) : sign (x^n) = (sign x)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,sign_mul,ih,pow_succ]

def infinitySign (p : ℝ[X]) (right : Bool) : ℤ :=
  sign p.leadingCoeff * (if right then 1 else (-1:ℤ)^p.natDegree)

assert_kernel_only sign_mul
assert_kernel_only sign_pow

end
end TetraStereo.Combinatorics.Universal
