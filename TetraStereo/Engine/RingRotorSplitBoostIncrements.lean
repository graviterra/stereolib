import TetraStereo.Engine.RingRotorSplitBoostUncorrelated

/-! # Constructing Brownian increments from a centered Gaussian process -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Boost
open Launch Missing Missing.OU Split

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ}

def clock (s t : ℝ) := min (max s 0) (max t 0)

/-- The Gaussian process is clamped at time zero on the negative half-line. -/
structure Brownian (μ : Measure Ω) (B : ℝ → Ω → ℝ) : Prop where
  zero : ∀ ω, B 0 ω = 0
  continuous : ∀ ω, Continuous (fun t => B t ω)
  meas : ∀ t, Measurable (B t)
  gaussian : IsGaussianProcess B μ
  mean : ∀ t, (∫ ω, B t ω ∂μ) = 0
  cov : ∀ s t, covariance (B s) (B t) μ = clock s t

namespace Brownian
variable (H : Brownian μ B)
include H

omit [IsProbabilityMeasure μ] in
lemma lp (t : ℝ) : MemLp (B t) 2 μ := (H.gaussian.hasGaussianLaw_eval t).memLp_two

theorem increments {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    μ.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t-s).toNNReal := by
  have hg := H.gaussian.hasGaussianLaw_sub (s := t) (t := s)
  have hm : Measurable (B t - B s) := (H.meas t).sub (H.meas s)
  have he : (∫ ω, (B t - B s) ω ∂μ) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub ((H.lp t).integrable (by norm_num)) ((H.lp s).integrable (by norm_num)),
      H.mean,H.mean,sub_zero]
  have hv : variance (B t - B s) μ = t-s := by
    rw [← covariance_self hm.aemeasurable,covariance_sub_left (H.lp t) (H.lp s)
      ((H.lp t).sub (H.lp s)),covariance_sub_right (H.lp t) (H.lp t) (H.lp s),
      covariance_sub_right (H.lp s) (H.lp t) (H.lp s)]
    simp [H.cov,clock,max_eq_left hs,max_eq_left (hs.trans ht),min_eq_left ht,min_eq_right ht]
  change μ.map (B t - B s) = _
  rw [hg.isGaussian_map.eq_gaussianReal,variance_map measurable_id.aemeasurable hm.aemeasurable,
    integral_map hm.aemeasurable measurable_id.aestronglyMeasurable]
  simp only [id_eq,Function.id_comp,he,hv]

assert_kernel_only increments
end Brownian

end TetraStereo.Engine.RingSaddle.Boost
