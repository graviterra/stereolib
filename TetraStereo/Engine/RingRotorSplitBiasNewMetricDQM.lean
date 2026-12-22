import TetraStereo.Engine.RingRotorSplitBiasNewRootDQM

/-! # The Fisher metric induced by the square-root densities -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

variable {b : ℝ} {ω : BrownianPath}


theorem Process.tangent_integral (P : Process μ ℱ B) (hb : 0 < b) (hx : 0 < x) :
    ‖P.observedTangent hb hx‖^2 =
      ∫ v, P.rootDerivative x x v ^ 2 ∂P.curveLaw x := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine (integral_congr_ae ?_).trans (integral_rnDeriv_smul (P.curve_ac hb hx))
  filter_upwards [(P.slope_mem hb hx).coeFn_toLp,P.rootDerivative_change hb hx hx]
    with v hv he
  unfold observedTangent
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,hv,he,mul_pow,
    P.reading_sq,smul_eq_mul]

theorem Process.tangent_fisher (P : Process μ ℱ B) (hb : 0 < b) (hx : 0 < x) :
    4 * ‖P.observedTangent hb hx‖^2 =
      ((∑' n : ℕ, (1:ℝ)/((n:ℝ)+1)^3) + 1/6)/x^2 := by
  have hm := rangeCurve_meas.mono P.whole_sub le_rfl
  rw [P.tangent_integral hb hx,← P.curve_fisher hx x,curveLaw,
    integral_map hm.aemeasurable ((P.rootDerivative_meas x x).pow_const (2:ℕ)).aestronglyMeasurable,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [P.rootDerivative_ae hx hx,P.full_square hx] with ω he hs
  rw [he,(curveLog_derivative hs x hx).deriv,rootSlope,curveRoot,
    show curveLog x ω x = 0 by simp [curveLog],zero_div,exp_zero]
  ring

theorem Process.fisher_metric (P : Process μ ℱ B) (hb : 0 < b) (hx : 0 < x) :
    DifferentiableAt ℝ (P.rootVector b) x ∧
    4 * ‖deriv (P.rootVector b) x‖^2 =
      ((∑' n : ℕ, (1:ℝ)/((n:ℝ)+1)^3) + 1/6)/x^2 := by
  have hd := P.observed_root_derivative hb hx
  exact ⟨hd.differentiableAt,hd.deriv.symm ▸ P.tangent_fisher hb hx⟩

assert_kernel_only Process.tangent_fisher
assert_kernel_only Process.fisher_metric
end TetraStereo.Engine.RingSaddle.Wiener
