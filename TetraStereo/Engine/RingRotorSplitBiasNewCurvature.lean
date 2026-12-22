import TetraStereo.Engine.RingRotorSplitBiasNewLogSeries

/-! # The expected negative log-likelihood curvature of the full observed curve -/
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

/-- A single explicit smooth log likelihood pulled back to the underlying path. -/
def curveLog (x : ℝ) (ω : BrownianPath) (y : ℝ) :=
  log y - log x - (y-x)*shortfall ω + log (switchLap ω y) - log (switchLap ω x)
def curveScore (ω : BrownianPath) (y : ℝ) :=
  1/y - shortfall ω + curveSlope ω y

theorem Process.curveLog_likelihood (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y) :
    ∀ᵐ ω ∂P.law x, exp (curveLog x ω y) =
      ((P.curveLaw y).rnDeriv (P.curveLaw x) (rangeCurve ω)).toReal := by
  filter_upwards [P.curve_likelihood hx hy,P.full_square hx] with ω hh hs
  rw [hh,(switch_quotient hs hx hy).tprod_eq,curveLog,exp_sub,exp_add,sub_eq_add_neg
    (log y - log x),exp_add,exp_sub,exp_log hy,exp_log hx,
    exp_log (switchLap_pos ω y),exp_log (switchLap_pos ω x),neg_mul]
  ring

theorem curveLog_derivative (hs : Summable (fun r : switches ω => (r:ℝ)^2))
    (x : ℝ) (hy : 0 < y) :
    HasDerivAt (curveLog x ω) (curveScore ω y) y := by
  have hu := ((Real.hasDerivAt_log hy.ne').sub_const (log x)).sub
    (((hasDerivAt_id' y).sub_const x).mul_const (shortfall ω))
  convert (hu.add (switch_log_deriv hs hy)).sub_const (log (switchLap ω x)) using 1
  unfold curveScore
  ring

theorem curveScore_derivative (hs : Summable (fun r : switches ω => (r:ℝ)^2))
    (hy : 0 < y) :
    HasDerivAt (curveScore ω) (-(1+curveCost y ω)/y^2) y := by
  have hu := ((hasDerivAt_const y (1:ℝ)).div (hasDerivAt_id' y) hy.ne').sub_const (shortfall ω)
  convert hu.add (switch_slope_deriv hs hy) using 1
  ring

theorem curveLog_second (hs : Summable (fun r : switches ω => (r:ℝ)^2))
    (x : ℝ) (hy : 0 < y) :
    HasDerivAt (deriv (curveLog x ω)) (-(1+curveCost y ω)/y^2) y := by
  apply (curveScore_derivative hs hy).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hy] with z hz
  exact (curveLog_derivative hs x hz).deriv

theorem Process.curve_fisher_curvature (P : Process μ ℱ B) (x : ℝ) (hy : 0 < y) :
    (∫ ω, -deriv (deriv (curveLog x ω)) y ∂P.law y) =
      ((∑' n : ℕ, (1:ℝ)/((n:ℝ)+1)^3) + 1/6)/y^2 := by
  refine Eq.trans (integral_congr_ae ?_) (P.curvature_integral hy)
  filter_upwards [P.full_square hy] with ω hs
  rw [(curveLog_second hs x hy).deriv,neg_div,neg_neg]

assert_kernel_only Process.curveLog_likelihood
assert_kernel_only curveLog_second
assert_kernel_only Process.curve_fisher_curvature
end TetraStereo.Engine.RingSaddle.Wiener
