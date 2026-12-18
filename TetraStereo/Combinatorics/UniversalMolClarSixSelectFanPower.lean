import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanPascal
import Mathlib.Data.Nat.Multiplicity

/-! # Every entry in a Pascal row of index one below a power of two is odd
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

theorem row {n t k : ℕ} (h : n + 1 = 2^t) (r : k ≤ n) :
    (n.choose k : ZMod 2) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have g : (2 : ℕ) ∣ (n+1).choose (k+1) := by
      rw [h]
      exact Nat.prime_two.dvd_choose_pow (by omega) (by omega)
    have e := (ZMod.natCast_eq_zero_iff ..).mpr g
    rw [Nat.choose_succ_succ,Nat.cast_add,ih (by omega)] at e
    exact add_left_cancel (e.trans (twice _).symm)

theorem row_1023 : ((344+679).choose 344 : ZMod 2) ≠ 0 := by
  rw [row (t := 10) (by decide) (by decide)]
  exact one_ne_zero

assert_kernel_only row
assert_kernel_only row_1023
end
end TetraStereo.Clar.Six.Fan
