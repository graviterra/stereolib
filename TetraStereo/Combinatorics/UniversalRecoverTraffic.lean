import TetraStereo.Combinatorics.UniversalRecoverDefectGap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Defs

/-! # The unlabelled number of failed returns determines an entire family of pair statistics -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Intrinsic
open Finset
variable {n : ℕ} [NeZero n] {w v : ZMod n → Bool}

/-- Count only probes launched between unlike colors. The first sum indexes
the displacement, the second the base point. All outputs are pooled. -/
def traffic (w : ZMod n → Bool) (t : ℕ) : ℕ :=
  ∑ d, ∑ a, if w a ≠ w (a+d) ∧ w a ≠ w (a+t*d) then 1 else 0

/-- Mismatches at the displacements t*d, with multiplicity. -/
def spread (w : ZMod n → Bool) (t : ℕ) : ℕ :=
  ∑ d, ∑ a, if w a ≠ w (a+t*d) then 1 else 0

theorem spread_zero (w : ZMod n → Bool) : spread w 0 = 0 := by simp [spread]
theorem traffic_zero (w : ZMod n → Bool) : traffic w 0 = 0 := by simp [traffic]
theorem traffic_one (w : ZMod n → Bool) : traffic w 1 = spread w 1 := by simp [traffic,spread]

private theorem triangle (a b c : Bool) :
    2*(if a ≠ b ∧ a ≠ c then 1 else 0) + (if b ≠ c then 1 else 0) =
    (if a ≠ b then 1 else 0) + (if a ≠ c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

theorem balance (w : ZMod n → Bool) (t : ℕ) :
    2 * traffic w (t+1) + spread w t = spread w 1 + spread w (t+1) := by
  unfold traffic spread
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  let f (a : ZMod n) := if w a ≠ w (a+t*d) then 1 else 0
  have shift : ∑ a, f (a+d) = ∑ a, f a := Equiv.sum_comp (Equiv.addRight d) f
  unfold f at shift
  rw [← shift,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have id : a + d + t*d = a + ((↑(t+1) : ZMod n)*d) := by
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc,add_comm d]
  rw [id,Nat.cast_one,one_mul]
  exact triangle _ _ _

/-- Exact integral reconstruction from one unsigned time series. -/
def unfoldCounts (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => 2 * b (t+1) + unfoldCounts b t - b 1

theorem read_spread (w : ZMod n → Bool) (t : ℕ) :
    unfoldCounts (traffic w) t = spread w t := by
  induction t with
  | zero => exact (spread_zero w).symm
  | succ t ih => rw [unfoldCounts,ih,balance,traffic_one,Nat.add_sub_cancel_left]

theorem traffic_iff :
    traffic w = traffic v ↔ spread w = spread v := by
  constructor
  · intro h
    funext t
    rw [← read_spread,← read_spread v,h]
  intro h
  funext t
  cases t with
  | zero => rw [traffic_zero,traffic_zero]
  | succ t =>
    have a := balance w t
    have b := balance v t
    rw [h] at a
    omega

assert_kernel_only spread_zero
assert_kernel_only traffic_zero
assert_kernel_only traffic_one
assert_kernel_only balance
assert_kernel_only read_spread
assert_kernel_only traffic_iff
end Intrinsic
end TetraStereo.Combinatorics.Universal.Recover
