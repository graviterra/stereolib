import TetraStereo.Engine.RingRotorSplitBiasNewDerivativeKernel

/-! # Conditional first and second derivatives, without assuming exponential moments -/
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

variable {ω : BrownianPath} {y : ℝ}

def turnKernelRatio (x y : ℝ) (ω : BrownianPath) :=
  exp (log (switchLap ω y) - log (switchLap ω x))
def turnKernelPrime (x y : ℝ) (ω : BrownianPath) :=
  turnKernelRatio x y ω * curveSlope ω y

theorem turnKernelRatio_deriv (hs : Summable (fun r : switches ω => (r:ℝ)^2))
    (x : ℝ) (hy : 0 < y) :
    HasDerivAt (fun z => turnKernelRatio x z ω) (turnKernelPrime x y ω) y :=
  ((switch_log_deriv hs hy).sub_const (log (switchLap ω x))).exp

theorem turnKernelPrime_deriv (hs : Summable (fun r : switches ω => (r:ℝ)^2))
    (hx : 0 < x) :
    HasDerivAt (fun z => turnKernelPrime x z ω)
      ((curveSlope ω x)^2 - curveCost x ω / x^2) x := by
  convert (turnKernelRatio_deriv hs x hx).mul (switch_slope_deriv hs hx) using 1
  simp only [turnKernelPrime,turnKernelRatio,sub_self,exp_zero,one_mul]
  ring

theorem Process.timeKernel_pred (P : Process μ ℱ B) (hx : 0 < x) (hy : x ≤ y) :
    (P.law x)[timeKernel x y | entireCurve] =ᵐ[P.law x] turnKernelRatio x y := by
  rcases hy.eq_or_lt with rfl|h
  · have h₁ : timeKernel x x = fun _ => 1 := by funext ω; simp [timeKernel]
    have h₂ : turnKernelRatio x x = fun _ => 1 := by funext ω; simp [turnKernelRatio]
    rw [h₁,h₂,condExp_const P.whole_sub]
  have hs : 0 < (y^2-x^2)/2 := by nlinarith
  have he := P.minimum_laplace hx hs
  rw [show x^2+2*((y^2-x^2)/2) = y^2 by ring,sqrt_sq (hx.le.trans hy)] at he
  filter_upwards [he] with ω hw
  rw [turnKernelRatio,exp_sub,exp_log (switchLap_pos ..),exp_log (switchLap_pos ..)]
  exact hw

theorem Process.timePrime_pred (P : Process μ ℱ B) (hx : 0 < x) (hy : x ≤ y) :
    (P.law x)[timePrime x y | entireCurve] =ᵐ[P.law x] turnKernelPrime x y := by
  apply derivative_conditional (f := timeKernel x) (f' := timePrime x) (g := turnKernelRatio x)
    (bound := fun ω => (y+1)*minimumTime ω) P.whole_sub
  · exact fun _ hz => P.timeKernel_integrable hx (hy.trans hz)
  · exact ae_of_all _ fun ω z _ => timeKernel_deriv x z ω
  · exact ae_of_all _ fun ω z hz => timePrime_le hx (hy.trans hz.1) hz.2 ω
  · exact (P.minimum_mean hx).1.const_mul _
  · exact fun _ hz => P.timeKernel_pred hx (hy.trans hz)
  exact (P.full_square hx).mono fun _ hw => turnKernelRatio_deriv hw x (hx.trans_le hy)

theorem Process.timeSecond_pred (P : Process μ ℱ B) (hx : 0 < x) :
    (P.law x)[timeSecond x x | entireCurve] =ᵐ[P.law x]
      fun ω => (curveSlope ω x)^2 - curveCost x ω / x^2 := by
  apply derivative_conditional (f := timePrime x) (f' := timeSecond x)
    (g := turnKernelPrime x) (bound := fun ω => (x+1)^2 * minimumTime ω ^2 + minimumTime ω)
    P.whole_sub
  · exact fun _ hz => P.timePrime_integrable hx hz
  · exact ae_of_all _ fun ω z _ => timePrime_deriv x z ω
  · exact ae_of_all _ fun ω z hz => timeSecond_le hx hz.1 hz.2 ω
  · exact ((P.minimum_square_int hx).const_mul _).add (P.minimum_mean hx).1
  · exact fun _ hz => P.timePrime_pred hx hz
  exact (P.full_square hx).mono fun _ hw => turnKernelPrime_deriv hw hx

assert_kernel_only Process.timePrime_pred
assert_kernel_only Process.timeSecond_pred
end TetraStereo.Engine.RingSaddle.Wiener
