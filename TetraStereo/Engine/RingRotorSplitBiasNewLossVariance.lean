import TetraStereo.Engine.RingRotorSplitBiasNewTiltMoment

/-! # Conditional and average variance of the time of the minimum -/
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

theorem Process.minimum_projection (P : Process μ ℱ B) (hx : 0 < x) :
    (fun ω => curveSlope ω x) =ᵐ[P.law x]
      fun ω => -x * ((P.law x)[minimumTime | entireCurve]) ω := by
  have h := P.timePrime_pred hx le_rfl
  have h₁ : timePrime x x = (-x) • minimumTime := by
    funext ω
    simp [timePrime,timeKernel]
  have h₂ : turnKernelPrime x x = fun ω => curveSlope ω x := by
    funext ω
    simp [turnKernelPrime,turnKernelRatio]
  rw [h₁,h₂] at h
  exact h.symm.trans (condExp_smul (-x) minimumTime entireCurve)

theorem Process.minimum_variance (P : Process μ ℱ B) (hx : 0 < x) :
    condVar entireCurve minimumTime (P.law x) =ᵐ[P.law x]
      fun ω => (((P.law x)[minimumTime | entireCurve]) ω - curveCost x ω / x^2) / x^2 := by
  have hm := (memLp_two_iff_integrable_sq (P.minimum_meas hx).aestronglyMeasurable).mpr
    (P.minimum_square_int hx)
  have he := P.timeSecond_pred hx
  have h₁ : timeSecond x x = (x^2) • (minimumTime^2) - minimumTime := by
    funext ω
    simp [timeSecond,timeKernel]
  rw [h₁] at he
  have hi : Integrable ((x^2) • (minimumTime^2)) (P.law x) :=
    hm.integrable_sq.const_mul _
  filter_upwards [he,condExp_sub hi (P.minimum_mean hx).1 entireCurve,
    condExp_smul (μ := P.law x) (x^2) (minimumTime^2) entireCurve,
    P.minimum_projection hx,condVar_ae_eq_condExp_sq_sub_sq_condExp P.whole_sub hm]
    with ω h h₁ h₂ h₃ h₄
  rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,smul_eq_mul,h₃] at h
  rw [h₄,Pi.sub_apply,Pi.pow_apply,eq_div_iff (sq_pos_of_pos hx).ne']
  linarith

theorem Process.average_variance (P : Process μ ℱ B) (hx : 0 < x) :
    (∫ ω, condVar entireCurve minimumTime (P.law x) ω ∂P.law x) =
      (4/3 - ∑' n : ℕ, (1:ℝ)/((n:ℝ)+1)^3)/x^4 := by
  obtain ⟨hi,he⟩ := P.loss_integral hx
  rw [integral_congr_ae (P.minimum_variance hx),integral_div,
    integral_sub integrable_condExp (hi.div_const _),integral_condExp P.whole_sub,
    integral_div,he,(P.minimum_mean hx).2,infoNumber]
  field_simp
  ring

assert_kernel_only Process.minimum_projection
assert_kernel_only Process.minimum_variance
assert_kernel_only Process.average_variance
end TetraStereo.Engine.RingSaddle.Wiener
