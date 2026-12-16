import TetraStereo.Combinatorics.FourRiseSpectrum
import TetraStereo.Combinatorics.FourSix

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law
variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

def delta (w v : ZMod n → Bool) (f : Scalar n) : ℝ :=
  (∑ r ∈ frames n, f (view w r)) - ∑ r ∈ frames n, f (view v r)

theorem dadd (f g : Scalar n) :
    delta w v (fun x => f x + g x) = delta w v f + delta w v g := by
  simp only [delta,sum_add_distrib]
  ring

theorem dmul (c : ℝ) (f : Scalar n) :
    delta w v (fun x => c * f x) = c * delta w v f := by
  simp only [delta,← mul_sum,mul_sub]

theorem dsum (f : ZMod n → Scalar n) :
    delta w v (fun x => ∑ i, f i x) = ∑ i, delta w v (f i) := by
  unfold delta
  rw [sum_comm, sum_comm (s := frames n) (f := fun r i => f i (view v r)),sum_sub_distrib]

def corr (x y : ZMod n → Bool) : ℝ := (n : ℝ) + ∑ i, spin (x i) * spin (y i)

def energy (w v : ZMod n → Bool) (k : ℕ) (f : Scalar n) : ℝ :=
  delta w v fun x => delta w v fun y => f x * f y * corr x y ^ k

def mark (i : ZMod n) (f : Scalar n) : Scalar n := fun x => spin (x i) * f x

theorem base (f : Scalar n) : energy w v 0 f = (delta w v f)^2 := by
  simp only [energy,pow_zero,mul_one,dmul]
  rw [delta,← sum_mul,← sum_mul,← sub_mul,pow_two]
  rfl

theorem advance (f : Scalar n) :
    energy w v (k+1) f = n * energy w v k f + ∑ i, energy w v k (mark i f) := by
  have h (x y : ZMod n → Bool) :
      f x * f y * corr x y ^ (k+1) =
      (n:ℝ) * (f x * f y * corr x y ^ k) +
        ∑ i, mark i f x * mark i f y * corr x y ^ k := by
    rw [pow_succ,← mul_assoc]
    conv_lhs => rhs; unfold corr
    rw [mul_add,mul_sum,mul_comm _ (n:ℝ)]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    unfold mark
    ring
  simp only [energy,h,dadd,dmul,dsum]

theorem positive (w v : ZMod n → Bool) (k : ℕ) (f : Scalar n) :
    0 ≤ energy w v k f := by
  induction k generalizing f with
  | zero => rw [base]; exact sq_nonneg _
  | succ k ih =>
    rw [advance]
    exact add_nonneg (mul_nonneg (by positivity) (ih _)) (sum_nonneg fun i _ => ih _)

theorem split_zero (f : Scalar n) :
    energy w v (k+1) f = 0 ↔ energy w v k f = 0 ∧ ∀ i, energy w v k (mark i f) = 0 := by
  rw [advance]
  have h (i : ZMod n) (_ : i ∈ (univ : Finset (ZMod n))) :=
    positive w v k (mark i f)
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [add_eq_zero_iff_of_nonneg (mul_nonneg hn.le (positive _ _ _ _)) (sum_nonneg h),
      mul_eq_zero, sum_eq_zero_iff_of_nonneg h]
  simp [hn.ne']

assert_kernel_only split_zero

end Law

end
end TetraStereo.Four
