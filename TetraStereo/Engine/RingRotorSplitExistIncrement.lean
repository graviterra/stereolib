import TetraStereo.Engine.RingRotorSplitExistSkeleton
import TetraStereo.Engine.RingRotorSplitExistScale

/-! # The Gaussian increment law at arbitrary deterministic times -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace TetraStereo.Engine.RingSaddle.Wiener.Construction

variable {ν : Measure (ℚ → ℝ)} [IsProbabilityMeasure ν] {B : ℝ → (ℚ → ℝ) → ℝ}

theorem Skeleton.increment (H : Skeleton ν)
    (hm : ∀ t, Measurable (B t))
    (ht : ∀ᵐ ω ∂ν, ∀ r : ℝ, Tendsto (fun n => ω (grid n r)) atTop (𝓝 (B r ω)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ν.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t-s).toNNReal := by
  let u (n : ℕ) : ℝ := (grid n t:ℝ) - (grid n s:ℝ)
  have hu (n) : 0 ≤ u n := sub_nonneg.mpr (by exact_mod_cast grid_mono n hst)
  have hv : Tendsto u atTop (𝓝 (t-s)) := by
    simpa [max_eq_left hs,max_eq_left (hs.trans hst)] using (grid_limit t).sub (grid_limit s)
  refine normal_limit (X := fun n ω => ω (grid n t) - ω (grid n s))
    (fun n => (measurable_pi_apply (grid n t)).sub (measurable_pi_apply (grid n s))) ((hm t).sub (hm s))
    ?_ hu hv (fun n => H.increments _ _ (grid_nonneg n s) (grid_mono n hst))
  filter_upwards [ht] with ω hω using (hω t).sub (hω s)

assert_kernel_only Skeleton.increment
end TetraStereo.Engine.RingSaddle.Wiener.Construction
