import TetraStereo.Engine.RingRotorSplitBiasNewConditionalDeriv

/-! # Derivative bounds for the time kernel in the drift parameter -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c d a x : ℝ}
open SplitTime

variable {z : ℝ}

def timeKernel (x y : ℝ) (ω : BrownianPath) :=
  exp (-((y^2-x^2)/2*minimumTime ω))
def timePrime (x y : ℝ) (ω : BrownianPath) :=
  -(y*minimumTime ω)*timeKernel x y ω
def timeSecond (x y : ℝ) (ω : BrownianPath) :=
  (y^2 * (minimumTime ω)^2 - minimumTime ω)*timeKernel x y ω

theorem timeKernel_deriv (x y : ℝ) (ω : BrownianPath) :
    HasDerivAt (fun u => timeKernel x u ω) (timePrime x y ω) y := by
  convert ((((((hasDerivAt_id' y).pow 2).sub_const (x^2)).div_const 2).mul_const
    (minimumTime ω)).neg.exp) using 1
  unfold timePrime timeKernel
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

theorem timePrime_deriv (x y : ℝ) (ω : BrownianPath) :
    HasDerivAt (fun u => timePrime x u ω) (timeSecond x y ω) y := by
  convert ((((hasDerivAt_id' y).mul_const (minimumTime ω)).neg).mul
    (timeKernel_deriv x y ω)) using 1
  unfold timeSecond timePrime
  simp only [Pi.neg_apply]
  ring

theorem timeKernel_le (hx : 0 < x) (hy : x ≤ a) (ω : BrownianPath) :
    timeKernel x a ω ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by nlinarith)
    (minimum_nonnegative ω)))

theorem Process.timeKernel_integrable (P : Process μ ℱ B) (hx : 0 < x) (hy : x ≤ a) :
    Integrable (timeKernel x a) (P.law x) := by
  have hm : AEMeasurable (timeKernel x a) (P.law x) :=
    (aemeasurable_const.mul (P.minimum_meas hx)).neg.exp
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  exact ae_of_all _ fun ω => (Real.norm_of_nonneg (exp_pos _).le).trans_le
    (timeKernel_le hx hy ω)

theorem timePrime_le (hx : 0 < x) (hy : x ≤ a) (hz : a ≤ z) (ω : BrownianPath) :
    ‖timePrime x a ω‖ ≤ z * minimumTime ω := by
  rw [timePrime,norm_mul,norm_neg,Real.norm_of_nonneg
    (mul_nonneg (hx.le.trans hy) (minimum_nonnegative ω)),Real.norm_of_nonneg (show 0 ≤ timeKernel x a ω from (exp_pos _).le)]
  exact (mul_le_of_le_one_right (mul_nonneg (hx.le.trans hy) (minimum_nonnegative ω))
    (timeKernel_le hx hy ω)).trans (mul_le_mul_of_nonneg_right hz (minimum_nonnegative ω))

theorem Process.timePrime_integrable (P : Process μ ℱ B) (hx : 0 < x) (hy : x ≤ a) :
    Integrable (timePrime x a) (P.law x) := by
  have hm : AEMeasurable (timePrime x a) (P.law x) :=
    (aemeasurable_const.mul (P.minimum_meas hx)).neg.mul
      (P.timeKernel_integrable hx hy).aemeasurable
  exact ((P.minimum_mean hx).1.const_mul a).mono' hm.aestronglyMeasurable
    (ae_of_all _ (timePrime_le hx hy le_rfl))

theorem timeSecond_le (hx : 0 < x) (hy : x ≤ a) (hz : a ≤ z) (ω : BrownianPath) :
    ‖timeSecond x a ω‖ ≤ z^2 * (minimumTime ω)^2 + minimumTime ω := by
  rw [timeSecond,norm_mul,Real.norm_of_nonneg (show 0 ≤ timeKernel x a ω from (exp_pos _).le)]
  refine (mul_le_of_le_one_right (norm_nonneg _) (timeKernel_le hx hy ω)).trans
    ((norm_sub_le _ _).trans ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ a^2 * (minimumTime ω)^2),
    Real.norm_of_nonneg (minimum_nonnegative ω)]
  have ha := hx.trans_le hy
  gcongr

theorem Process.minimum_square_int (P : Process μ ℱ B) (hx : 0 < x) :
    Integrable (fun ω => minimumTime ω ^ 2) (P.law x) := by
  apply ((P.combined_square hx).1.div_const (x^2)).mono'
    ((P.minimum_meas hx).pow_const 2).aestronglyMeasurable
  filter_upwards [P.offset_nonneg hx] with ω hw
  rw [Real.norm_of_nonneg (sq_nonneg _),le_div_iff₀ (sq_pos_of_pos hx),mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hx.le (minimum_nonnegative ω)) (le_add_of_nonneg_left hw) 2

assert_kernel_only Process.minimum_square_int
end TetraStereo.Engine.RingSaddle.Wiener
