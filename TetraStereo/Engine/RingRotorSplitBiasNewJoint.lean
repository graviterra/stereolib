import TetraStereo.Engine.RingRotorSplitBiasNewRetrospective

/-! # Joint Laplace transform of the minimum time and depth -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x : ℝ}

theorem exponential_tilt_mean {r b : ℝ} (hr : 0 < r) (hb : b < r) :
    (∫ z, exp (b*z) ∂expMeasure r) = r/(r-b) := by
  have hm (u) : Measurable (gammaPDF 1 u) := (measurable_gammaPDFReal 1 u).ennreal_ofReal
  have hd := sub_pos.mpr hb
  have hi : (∫ z, (gammaPDF 1 (r-b) z).toReal) = 1 := by
    rw [integral_toReal (hm _).aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      lintegral_gammaPDF_eq_one one_pos hd,ENNReal.toReal_one]
  rw [expMeasure,gammaMeasure,integral_withDensity_eq_integral_toReal_smul (hm _)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun z => (gammaPDF 1 r z).toReal • exp (b*z)) =
      fun z => r/(r-b) * (gammaPDF 1 (r-b) z).toReal := by
    funext z
    rw [gammaPDF,gammaPDF,ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos hr _),
      ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos hd _),smul_eq_mul]
    unfold gammaPDFReal
    split
    · simp only [rpow_one,Gamma_one,div_one,sub_self,rpow_zero,mul_one]
      rw [mul_assoc,← exp_add,show -(r*z) + b*z = -((r-b)*z) by ring]
      field_simp
    · simp
  rw [he,integral_const_mul,hi,mul_one]

theorem Process.minimum_joint (P : Process μ ℱ B) (hx : 0 < x) (hs : 0 < s) (ht : 0 ≤ t) :
    (∫ ω, exp (-(s*minimumTime ω + t*shortfall ω)) ∂P.law x) =
      2*x/(x+√(x^2+2*s)+t) := by
  have he : (fun ω => exp (-(s*minimumTime ω + t*shortfall ω))) =ᵐ[P.law x]
      (fun ω => exp (-(s*minimumTime ω + t*observedOffset ω))) := by
    filter_upwards [P.offset_eq hx] with ω hw
    rw [hw]
  rw [integral_congr_ae he,P.minimum_mixed hx hs ht]
  let y := √(x^2+2*s)
  have hy : 0 < y := by unfold y; positivity
  rw [exponential_tilt_mean (show 0 < 2*y by positivity) (show y-x-t < 2*y by linarith),
    show 2*y-(y-x-t) = x+y+t by ring]
  change x/y * (2*y/(x+y+t)) = 2*x/(x+y+t)
  field_simp

theorem Process.minimum_transform (P : Process μ ℱ B) (hx : 0 < x) (hs : 0 < s) :
    (∫ ω, exp (-(s*minimumTime ω)) ∂P.law x) = 2*x/(x+√(x^2+2*s)) := by
  simpa using P.minimum_joint hx hs (le_refl 0)

theorem Process.minimum_diff (P : Process μ ℱ B) (hx : 0 < x) (hs : 0 < s) :
    (∫ ω, Clock.diff s (minimumTime ω) ∂P.law x) = 2/(x+√(x^2+2*s))^2 := by
  have hi : Integrable (fun ω => exp (-(s*minimumTime ω))) (P.law x) :=
    Integrable.of_integral_ne_zero ((P.minimum_transform hx hs).trans_ne (by positivity))
  unfold Clock.diff
  rw [integral_div,integral_sub (integrable_const _) hi,P.minimum_transform hx hs,
    integral_const,probReal_univ,one_smul]
  have he := sq_sqrt (show 0 ≤ x^2+2*s by positivity)
  field_simp
  nlinarith

assert_kernel_only Process.minimum_joint
assert_kernel_only Process.minimum_diff
end TetraStereo.Engine.RingSaddle.Wiener
