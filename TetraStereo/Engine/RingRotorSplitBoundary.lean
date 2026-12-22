import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorSplitTiming

/-!
# Sharp transition for a thermostat timing error that vanishes with the frame index
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Split

open MeasureTheory GaussianBound
namespace Schedule
variable {ι : Type*} (S : Schedule ι) (x y : Phase ι)

/-- At all positive step indices the ratio is [(n+1)/(n+2)]^p.
This form avoids dividing by a possibly tiny drift time in the product proof. -/
def PowerClock (p : ℝ) : Prop :=
  ∀ n, S.ratio n = ((n:ℝ) + 1)^p / (((n+1:ℕ):ℝ) + 1)^p

lemma power_memory {p : ℝ} (hp : S.PowerClock p) (n : ℕ) :
    S.memory n = 1 / ((n:ℝ) + 1)^p := by
  induction n with
  | zero => simp [memory]
  | succ n ih =>
    rw [memory, Finset.prod_range_succ, ← memory, ih, hp]
    have hp' : 0 < ((n:ℝ) + 1)^p := by positivity
    field_simp

/-- With bounded nonzero gains, the timing approaches the midpoint from the
contracting side when p is positive. Memory persists all the way to p = 1/2. -/
theorem power_timing (i : ι) {p c C : ℝ} (hp : S.PowerClock p) (hc : 0 < c)
    (h : ∀ n, c ≤ S.gain i n ^ 2 ∧ S.gain i n ^ 2 ≤ C) :
    S.visible i ↔ p ≤ 1 / 2 := by
  have he : (fun n => S.memory n ^ 2) = fun n : ℕ => 1 / |(n:ℝ) + 1| ^ (p * 2) := by
    funext n
    have hn : 0 ≤ (n:ℝ) + 1 := by positivity
    rw [S.power_memory hp,div_pow,one_pow,abs_of_nonneg hn,
      ← Real.rpow_mul_natCast hn]
    norm_num
  rw [S.timing i hc h, he, Real.summable_one_div_nat_add_rpow, not_lt]
  constructor <;> intro h' <;> linarith

assert_kernel_only power_memory
assert_kernel_only power_timing

end Schedule
end TetraStereo.Engine.RingSaddle.Split
end
