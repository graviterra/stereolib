import TetraStereo.Engine.RingRotorSplitExistSkeleton
import TetraStereo.Engine.RingRotorSplitExistFourth

/-! # Uniform fourth moment control on all rational pairs -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace TetraStereo.Engine.RingSaddle.Wiener.Construction

variable {ν : Measure (ℚ → ℝ)} {B : ℝ → (ℚ → ℝ) → ℝ}

theorem Skeleton.truncate (H : Skeleton ν) (q : ℚ) :
    ∀ᵐ ω ∂ν, ω q = ω (max q 0) := by
  rcases le_total 0 q with h|h
  · simp [max_eq_left h]
  filter_upwards [H.nonpos q h,H.nonpos 0 le_rfl] with ω hω hω'
  rw [max_eq_right h,hω,hω']

theorem Skeleton.ordered (H : Skeleton ν) {s t : ℚ} (hst : s ≤ t) :
    Integrable (fun ω => (ω t-ω s)^4) ν ∧
      (∫ ω, (ω t-ω s)^4 ∂ν) ≤ allowance * ((t:ℝ)-(s:ℝ))^2 := by
  have hle : max s 0 ≤ max t 0 := max_le_max hst le_rfl
  have hu : 0 ≤ ((max t 0:ℚ):ℝ) - ((max s 0:ℚ):ℝ) := sub_nonneg.mpr (by exact_mod_cast hle)
  have he : (fun ω : ℚ → ℝ => ω t - ω s) =ᵐ[ν] (fun ω => ω (max t 0) - ω (max s 0)) := by
    filter_upwards [H.truncate s,H.truncate t] with ω hω hω'
    rw [hω,hω']
  have h := fourth hu ((measurable_pi_apply t).sub (measurable_pi_apply s))
    ((Measure.map_congr he).trans (H.increments _ _ (le_max_right _ _) hle))
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu ?_ 2) allowance_pos.le)⟩
  push_cast
  have hst' : (s:ℝ) ≤ t := by exact_mod_cast hst
  rcases le_total 0 (t:ℝ) with ht|ht
  · rw [max_eq_left ht]
    exact sub_le_sub_left (le_max_left _ _) _
  rw [max_eq_right ht,max_eq_right (hst'.trans ht)]
  linarith

theorem Skeleton.panel (H : Skeleton ν) (s t : ℚ) :
    Integrable (fun ω => (ω t-ω s)^4) ν ∧
      (∫ ω, (ω t-ω s)^4 ∂ν) ≤ allowance * ((t:ℝ)-(s:ℝ))^2 := by
  rcases le_total s t with h|h
  · exact H.ordered h
  simpa only [show ∀ x y : ℝ, (x-y)^4 = (y-x)^4 by intros; ring,
    show ∀ x y : ℝ, (x-y)^2 = (y-x)^2 by intros; ring] using H.ordered h

assert_kernel_only Skeleton.panel
end TetraStereo.Engine.RingSaddle.Wiener.Construction
