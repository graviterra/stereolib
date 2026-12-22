import TetraStereo.KernelOnly
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance

/-! # A lower Chernoff estimate for the diffusive storage boundary -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ℝ} {K t : ℝ}

theorem square_lower {u : ℝ} (hu : -1 ≤ u) :
    1+u+u^2/4 ≤ exp u := by
  have h := Real.add_one_le_exp (u/2)
  calc
    _ = (u/2+1)^2 := by ring
    _ ≤ (exp (u/2))^2 := pow_le_pow_left₀ (by linarith) h 2
    _ = exp u := by rw [sq, ← exp_add]; congr 1; ring

theorem mgf_floor (hm : Measurable Y) (hb : ∀ᵐ ω ∂μ, |Y ω| ≤ K)
    (hz : (∫ ω, Y ω ∂μ) = 0) (ht : |t| * K ≤ 1) :
    1+t^2*variance Y μ/4 ≤ mgf Y μ t := by
  have hl : MemLp Y 2 μ :=
    MemLp.of_bound hm.aestronglyMeasurable K (by simpa [Real.norm_eq_abs] using hb)
  have hi := hl.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm.aemeasurable
    (a := -K) (b := K) (by simpa [abs_le,mem_Icc] using hb) hz
  have he : variance Y μ = ∫ ω, (Y ω)^2 ∂μ := by
    rw [variance_eq_integral hm.aemeasurable,hz]
    simp
  calc
    _ = ∫ ω, ((1+t*Y ω) + (t^2/4)*(Y ω)^2) ∂μ := by
      rw [integral_add (f := fun ω => 1+t*Y ω) ((integrable_const _).add (hi.const_mul _))
        (hl.integrable_sq.const_mul _),integral_add (integrable_const _) (hi.const_mul _),
        integral_const_mul,hz,integral_const_mul,he]
      simp
      ring
    _ ≤ _ := by
      refine integral_mono_ae (((integrable_const _).add (hi.const_mul _)).add
        (hl.integrable_sq.const_mul _)) (hg.integrable_exp_mul t) ?_
      filter_upwards [hb] with ω hw
      have ha : |t*Y ω| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hw (abs_nonneg t)).trans ht
      exact le_trans (by exact le_of_eq (by ring)) (square_lower (abs_le.mp ha).1)

assert_kernel_only mgf_floor
end TetraStereo.Engine.RingSaddle.Width
