import TetraStereo.Engine.RingRotorSplitBiasNewRates
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! # A countable stream of unit-rate exponentials -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
namespace ExponentialStream
variable {ι : Type*}
local instance unitExpProb : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

def law (ι : Type*) := Measure.infinitePi (fun _ : ι => expMeasure 1)

instance law_prob (ι : Type*) : IsProbabilityMeasure (law ι) := by
  unfold law
  infer_instance

theorem unit_positive : ∀ᵐ z ∂expMeasure 1, 0 ≤ z := by
  rw [ae_iff]
  simp only [not_le]
  change expMeasure 1 (Iio 0) = 0
  rw [expMeasure,gammaMeasure,withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

private theorem hmg (t : ℝ) : Measurable (gammaPDF 1 t) := (measurable_gammaPDFReal 1 t).ennreal_ofReal

theorem unit_mean : (∫⁻ z, ENNReal.ofReal z ∂expMeasure 1) = 1 := by
  rw [expMeasure,gammaMeasure,lintegral_withDensity_eq_lintegral_mul _
    (hmg 1) (show Measurable (fun z : ℝ => ENNReal.ofReal z) by fun_prop)]
  refine Eq.trans (lintegral_congr ?_) (lintegral_gammaPDF_eq_one
    (show (0:ℝ) < 2 by norm_num) one_pos)
  intro z
  rw [Pi.mul_apply,gammaPDF,← ENNReal.ofReal_mul (gammaPDFReal_nonneg one_pos one_pos _)]
  simp only [gammaPDF,gammaPDFReal]
  have h2 : Real.Gamma 2 = 1 := by simpa only [one_add_one_eq_two,Gamma_one,mul_one] using (Gamma_add_one (show (1:ℝ) ≠ 0 from one_ne_zero))
  split <;> norm_num [h2,mul_comm]

theorem unit_laplace (ht : 0 ≤ t) :
    (∫ z, exp (-(t*z)) ∂expMeasure 1) = (1+t)⁻¹ := by
  have hm := hmg 1
  have hr : 0 < 1+t := by positivity
  have hi : (∫ z, (gammaPDF 1 (1+t) z).toReal) = 1 := by
    rw [integral_toReal (hmg (1+t)).aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      lintegral_gammaPDF_eq_one one_pos hr,ENNReal.toReal_one]
  rw [expMeasure,gammaMeasure,integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun z => (ENNReal.ofReal (gammaPDFReal 1 1 z)).toReal • exp (-(t*z))) =
      fun z => (1+t)⁻¹ * (gammaPDF 1 (1+t) z).toReal := by
    funext z
    rw [gammaPDF,ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos one_pos _),
      ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos hr _),smul_eq_mul]
    unfold gammaPDFReal
    split
    · simp only [rpow_one,Gamma_one,div_one,sub_self,rpow_zero,mul_one,one_mul]
      rw [← exp_add,show -z + -(t*z) = -((1+t)*z) by ring]
      field_simp
    · simp
  change (∫ z, (ENNReal.ofReal (gammaPDFReal 1 1 z)).toReal • exp (-(t*z))) = _
  rw [he,integral_const_mul,hi,mul_one]

theorem coord (i : ι) : (law ι).map (fun z => z i) = expMeasure 1 :=
  Measure.infinitePi_map_eval (fun _ : ι => expMeasure 1) i

theorem independent (ι : Type*) : iIndepFun (fun i (z : ι → ℝ) => z i) (law ι) :=
  iIndepFun_infinitePi (P := fun _ : ι => expMeasure 1)
    (X := fun _ (u : ℝ) => u) (fun _ => measurable_id)

assert_kernel_only unit_mean
assert_kernel_only unit_laplace
assert_kernel_only independent
end ExponentialStream
end TetraStereo.Engine.RingSaddle.Wiener
