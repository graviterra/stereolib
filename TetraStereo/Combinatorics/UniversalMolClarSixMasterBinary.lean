import TetraStereo.Combinatorics.UniversalMolClarSixMasterStep
import Mathlib.Data.Nat.Digits.Defs

/-! # Counting binary digits for the degree recursion
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


def alpha (n : ℕ) := (Nat.digits 2 n).sum

theorem alpha_zero : alpha 0 = 0 := by simp [alpha]

theorem alpha_step {n : ℕ} (p : 0 < n) : alpha n = n%2 + alpha (n/2) := by
  rw [alpha,alpha,Nat.digits_eq_cons_digits_div (by decide : 1 < 2) p.ne',List.sum_cons]

theorem alpha_even (r : ℕ) : alpha (2*r) = alpha r := by
  by_cases p : r = 0
  · simp [p]
  rw [alpha_step (show 0 < 2*r by omega),show (2*r)%2 = 0 by omega,
    show 2*r/2 = r by omega,zero_add]

theorem alpha_odd (r : ℕ) : alpha (2*r+1) = alpha r+1 := by
  rw [alpha_step (show 0 < 2*r+1 by omega),show (2*r+1)%2 = 1 by omega,
    show (2*r+1)/2 = r by omega,add_comm]

theorem alpha_le (n : ℕ) : alpha n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases p : n = 0
    · rw [p,alpha_zero]
    rw [alpha_step (by omega)]
    have t := ih (n/2) (by omega)
    omega

theorem alpha_patch : alpha 679 = 6 := by decide

assert_kernel_only alpha_even
assert_kernel_only alpha_odd
assert_kernel_only alpha_patch
end
end TetraStereo.Clar.Six.Master
