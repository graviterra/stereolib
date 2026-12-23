import TetraStereo.KernelOnly
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Quantitative transfer for bounded Lipschitz tests -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
variable {n j : ℕ}

open scoped NNReal
variable {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → E}
    {f : E → ℝ} {D ε : ℝ} {k : ℝ≥0}

omit [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem test_norm (x y : E) (hf : ∀ x y, dist (f x) (f y) ≤ D) : ‖f x‖ ≤ D+|f y| := by
  rw [norm_eq_abs]
  simpa only [Real.dist_eq,sub_zero] using
    (dist_triangle (f x) (f y) 0).trans (add_le_add (hf x y) le_rfl)

theorem test_distance (x : E) (hx : Measurable X) (hy : Measurable Y)
    (hf : ∀ x y, dist (f x) (f y) ≤ D) (hk : LipschitzWith k f) (he : 0 < ε) :
    dist (∫ ω, f (X ω) ∂μ) (∫ ω, f (Y ω) ∂μ) ≤
      k * ε + D * μ.real {ω | ε < dist (X ω) (Y ω)} := by
  let S := {ω | ε < dist (X ω) (Y ω)}
  have hs : MeasurableSet S := measurableSet_lt measurable_const (hx.dist hy)
  have hi {Z : Ω → E} (hm : Measurable Z) : Integrable (fun ω => f (Z ω)) μ :=
    Integrable.of_bound (hk.continuous.measurable.comp hm).aestronglyMeasurable (D+|f x|)
      (Eventually.of_forall fun ω => test_norm _ _ hf)
  have hi' := (integrable_const (μ := μ) D).indicator hs
  rw [dist_eq_norm, ← integral_sub (hi hx) (hi hy)]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ ω, k*ε + S.indicator (fun _ => D) ω ∂μ := by
      apply integral_mono ((hi hx).sub (hi hy)).norm ((integrable_const _).add hi')
      intro ω
      simp only [Pi.add_apply,Pi.sub_apply,← dist_eq_norm]
      by_cases h : ω ∈ S
      · rw [Set.indicator_of_mem h]
        exact (hf _ _).trans (le_add_of_nonneg_left (by positivity))
      rw [Set.indicator_of_notMem h,add_zero]
      exact (hk.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (not_lt.mp h) k.2)
    _ = _ := by
      rw [integral_add (integrable_const _) hi', integral_const,probReal_univ,one_smul,
        integral_indicator hs,setIntegral_const,smul_eq_mul,mul_comm (μ.real S)]
assert_kernel_only test_distance
end TetraStereo.Engine.RingSaddle.Width
