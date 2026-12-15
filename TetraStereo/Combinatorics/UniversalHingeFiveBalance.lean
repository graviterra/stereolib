import TetraStereo.Combinatorics.UniversalFlipCutAffine
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The sharp balance penalty for an odd number of sites

The sign vector of a balanced real weight vector has inner product equal
to its one-norm. Subtracting the mean sign preserves this inner product.
When the number of entries is odd the sign sum cannot vanish, yielding
the exact correction to Cauchy's inequality, including zero weights.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Five
open Finset
noncomputable section

variable {I : Type*}

private def bit (w : I → ℝ) (i : I) : ℕ := if w i < 0 then 0 else 1
private def sign (w : I → ℝ) (i : I) : ℝ := 2 * bit w i - 1

private theorem sign_mul (w : I → ℝ) (i : I) : sign w i * w i = |w i| := by
  by_cases h : w i < 0
  · simp [sign,bit,h,abs_of_neg h]
  norm_num [sign,bit,h,abs_of_nonneg (le_of_not_gt h)]

private theorem sign_sq (w : I → ℝ) (i : I) : sign w i ^ 2 = 1 := by
  by_cases h : w i < 0 <;> norm_num [sign,bit,h]

private theorem parity (n m : ℕ) : ((n % 2 : ℕ) : ℝ) ≤ (2*(m:ℝ)-n)^2 := by
  by_cases h : n % 2 = 0
  · rw [h,Nat.cast_zero]
    exact sq_nonneg _
  rw [show n % 2 = 1 by omega,Nat.cast_one]
  rcases (show 2*m+1 ≤ n ∨ n+1 ≤ 2*m by omega) with a|a
  · have b : 2*(m:ℝ)+1 ≤ n := by exact_mod_cast a
    nlinarith
  have b : (n:ℝ)+1 ≤ 2*m := by exact_mod_cast a
  nlinarith

theorem balance [Fintype I] (w : I → ℝ) (hz : ∑ i, w i = 0) :
    (Fintype.card I : ℝ) * (∑ i, |w i|)^2 ≤
      ((Fintype.card I : ℝ)^2 - ((Fintype.card I % 2 : ℕ) : ℝ)) * ∑ i, (w i)^2 := by
  let n : ℝ := Fintype.card I
  let t : ℝ := ∑ i, sign w i
  have signSum : ((Fintype.card I % 2 : ℕ) : ℝ) ≤ t^2 := by
    have e : t = 2*((∑ i, bit w i : ℕ) : ℝ)-n := by
      simp [t,sign,n,sum_sub_distrib,← mul_sum]
    rw [e]
    exact parity _ _
  by_cases z : n = 0
  · have c : Fintype.card I = 0 := by unfold n at z; exact_mod_cast z
    simp [c]
  let a (i : I) := sign w i - t/n
  have dot : ∑ i, a i * w i = ∑ i, |w i| := by
    simp only [a,sub_mul,sign_mul,sum_sub_distrib,← mul_sum,hz,mul_zero,sub_zero]
  have variance : n * ∑ i, a i ^ 2 = n^2 - t^2 := by
    simp only [a,sub_sq,sign_sq,sum_add_distrib,sum_sub_distrib,
      mul_assoc,← mul_sum,← sum_mul,sum_const,card_univ,nsmul_eq_mul]
    change n * (n*1 - 2*(t*(t/n)) + n*(t/n)^2) = _
    field_simp
    ring
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have cs := mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ a w) hn
  rw [dot,← mul_assoc,variance] at cs
  exact cs.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left signSum _) (sum_nonneg fun i _ =>
    sq_nonneg _))

assert_kernel_only balance
end
end TetraStereo.Combinatorics.Universal.Hinge.Five
