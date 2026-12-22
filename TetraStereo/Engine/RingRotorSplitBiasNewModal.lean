import TetraStereo.Engine.RingRotorSplitBiasNewInformation

/-! # The full curve score as a sum of tilted exponential means -/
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


theorem exponent_prime {ι : Type*} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hs : Summable u) (hx : 0 < x) :
    HasDerivAt (exponent u) (∑' i, tiltedMeans u x i) x := by
  apply hasDerivAt_tsum_of_isPreconnected
    (g := fun i => fun t => log (1+t*u i))
    (g' := fun i => fun t => tiltedMeans u t i)
    hs isOpen_Ioi isPreconnected_Ioi _ _ (show x ∈ Ioi 0 from hx)
    (log_sum hu hs hx) (show x ∈ Ioi 0 from hx)
  · intro i t ht
    have hp := hu i
    change 0 < t at ht
    simpa only [one_mul,tiltedMeans] using
      (((hasDerivAt_id' t).mul_const (u i)).const_add 1).log (by positivity)
  · intro i t ht
    have hp := hu i
    change 0 < t at ht
    change ‖u i/(1+t*u i)‖ ≤ u i
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self hp (le_add_of_nonneg_right (mul_nonneg ht.le hp))

theorem curveSlope_modes (hs : Summable (fun r : switches ω => (r:ℝ)^2))
    (hx : 0 < x) :
    curveSlope ω x = -x * ∑' i, minimumMeans x ω i := by
  have hu := exponent_prime (modes_pos _) (modes_sum hs.hasSum).summable
    (show 0 < x^2/2 by positivity)
  have ht := (hu.comp x (((hasDerivAt_id' x).pow 2).div_const 2)).neg
  have he := switch_log_deriv hs hx
  simp only [switchLap,lap,Real.log_exp] at he
  refine (he.unique ht).trans ?_
  unfold minimumMeans
  ring

theorem curveSlope_control (hs : Summable (fun r : switches ω => (r:ℝ)^2))
    (hb : 0 < b) (hy : b ≤ y) :
    0 ≤ -curveSlope ω y ∧ -curveSlope ω y ≤ y/b * (-curveSlope ω b) := by
  have hp := hb.trans_le hy
  have hu := (modes_sum hs.hasSum).summable
  have hr := modes_pos (fun r : switches ω => (r:ℝ))
  have hi (z : ℝ) (i : switches ω × ℕ) : 0 ≤ minimumMeans z ω i := by
    unfold minimumMeans tiltedMeans
    have := hr i
    positivity
  have ht : (∑' i, minimumMeans y ω i) ≤ ∑' i, minimumMeans b ω i := by
    apply Summable.tsum_le_tsum _
      (tiltedMeans_sum hr hu (show 0 < y^2/2 by positivity))
      (tiltedMeans_sum hr hu (show 0 < b^2/2 by positivity))
    intro i
    unfold tiltedMeans
    have := hr i
    gcongr
  rw [curveSlope_modes hs hp,curveSlope_modes hs hb,neg_mul,neg_mul,neg_neg,neg_neg,
    ← mul_assoc,div_mul_cancel₀ _ hb.ne']
  exact ⟨mul_nonneg hp.le (tsum_nonneg (hi y)),mul_le_mul_of_nonneg_left ht hp.le⟩

assert_kernel_only curveSlope_modes
assert_kernel_only curveSlope_control
end TetraStereo.Engine.RingSaddle.Wiener
