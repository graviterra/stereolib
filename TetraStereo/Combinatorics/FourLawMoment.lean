import TetraStereo.Combinatorics.FourLawRow

namespace TetraStereo.Four
open Finset
section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law
variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

def agree (x y : ZMod n → Bool) : ℕ :=
  ∑ i, if x i = y i then 1 else 0

def moment (k : ℕ) (x y : ZMod n → Bool) : ℕ :=
  ∑ r ∈ frames n, agree x (view y r) ^ k

def Tie (k : ℕ) (x y : ZMod n → Bool) : Prop :=
  moment k x x + moment k y y = moment k x y + moment k y x

instance (x y : ZMod n → Bool) (k : ℕ) : Decidable (Tie k x y) := by
  unfold Tie; infer_instance

theorem corr_eq (x y : ZMod n → Bool) : corr x y = 2 * (agree x y : ℝ) := by
  have h : (n:ℝ) = ∑ _i : ZMod n, (1 : ℝ) := by simp [ZMod.card]
  unfold corr agree
  rw [h,← sum_add_distrib,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  cases a : x i <;> cases b : y i <;> norm_num [spin,a,b]

theorem row_eq (x y : ZMod n → Bool) : row k x y = 2^k * (moment k x y : ℝ) := by
  simp only [row,corr_eq,mul_pow,moment,Nat.cast_sum,Nat.cast_pow,mul_sum]

/-- Equality of one scalar moment contrast captures the entire degree-k record. -/
theorem moment_law : Tie k w v ↔ scans k w = scans k v := by
  rw [← criterion,double_sum,mul_eq_zero,or_iff_right (has_frame n).ne',sub_eq_zero]
  simp only [row_eq,← mul_add,← Nat.cast_add]
  rw [mul_right_inj' (by positivity : (2:ℝ)^k ≠ 0),Nat.cast_inj]
  rfl

theorem contrast_nonneg (x y : ZMod n → Bool) (k : ℕ) :
    moment k x y + moment k y x ≤ moment k x x + moment k y y := by
  have h := positive x y k (fun _ => 1)
  rw [double_sum] at h
  have t := nonneg_of_mul_nonneg_right h (has_frame n)
  rw [sub_nonneg] at t
  simp only [row_eq,← mul_add,← Nat.cast_add] at t
  exact_mod_cast (le_of_mul_le_mul_left t (by positivity : (0:ℝ) < 2^k))

assert_kernel_only moment_law
assert_kernel_only contrast_nonneg

end Law

end
end TetraStereo.Four
