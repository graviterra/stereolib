import TetraStereo.Engine.RingRotorSplitWienerProcess
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Passing independence through almost-sure finite-vector convergence -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace TetraStereo.Engine.RingSaddle.Wiener.Construction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

theorem test_limit {X : ℕ → Ω → E} {Z : Ω → E} (hx : ∀ n, Measurable (X n))
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) (f : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, f (X n ω) ∂μ) atTop (𝓝 (∫ ω, f (Z ω) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (hx n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun ω => f.norm_coe_le_norm _) ?_
  filter_upwards [ht] with ω hω using (f.continuous.tendsto _).comp hω

theorem independent_limit {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ} {Z : Ω → E} {U : Ω → ℝ}
    (hx : ∀ n, Measurable (X n)) (hy : ∀ n, Measurable (Y n))
    (hz : Measurable Z) (hu : Measurable U) (hi : ∀ n, IndepFun (X n) (Y n) μ)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)))
    (hv : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (U ω))) :
    IndepFun Z U μ := by
  refine indepFun_of_bcf hz.aemeasurable hu.aemeasurable fun f g => ?_
  have hlim : Tendsto (fun n => ∫ ω, f (X n ω) * g (Y n ω) ∂μ) atTop
      (𝓝 (∫ ω, f (Z ω) * g (U ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖*‖g‖)
      (fun n => ((f.continuous.measurable.comp (hx n)).mul
        (g.continuous.measurable.comp (hy n))).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_) ?_
    · rw [norm_mul]
      exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
    filter_upwards [ht,hv] with ω hω hω' using
      ((f.continuous.tendsto _).comp hω).mul ((g.continuous.tendsto _).comp hω')
  refine tendsto_nhds_unique hlim (((test_limit hx ht f).mul (test_limit hy hv g)).congr' ?_)
  exact Eventually.of_forall fun n => ((hi n).comp f.continuous.measurable
    g.continuous.measurable).integral_fun_mul_eq_mul_integral
      (f.continuous.measurable.comp (hx n)).aestronglyMeasurable
      (g.continuous.measurable.comp (hy n)).aestronglyMeasurable |>.symm

assert_kernel_only independent_limit
end TetraStereo.Engine.RingSaddle.Wiener.Construction
