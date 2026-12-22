import TetraStereo.Engine.RingRotorSplitBiasNewFisher

/-! # Polynomial moments of the terminal offset -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x : ℝ}

theorem exponential_nat_moment {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (∫ z, z^n ∂expMeasure r) = (n.factorial:ℝ)/r^n := by
  have hm (u) : Measurable (gammaPDF u r) := (measurable_gammaPDFReal u r).ennreal_ofReal
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hi : (∫ z, (gammaPDF (n+1) r z).toReal) = 1 := by
    rw [integral_toReal (hm _).aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      lintegral_gammaPDF_eq_one hn hr,ENNReal.toReal_one]
  rw [expMeasure,gammaMeasure,integral_withDensity_eq_integral_toReal_smul (hm _)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun z => (gammaPDF 1 r z).toReal • z^n) =
      fun z => (n.factorial:ℝ)/r^n * (gammaPDF (n+1) r z).toReal := by
    funext z
    rw [gammaPDF,gammaPDF,ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos hr _),
      ENNReal.toReal_ofReal (gammaPDFReal_nonneg hn hr _),smul_eq_mul]
    unfold gammaPDFReal
    split
    · simp only [rpow_one,Gamma_one,div_one,sub_self,rpow_zero,mul_one,add_sub_cancel_right,
        Real.rpow_natCast,Real.Gamma_nat_eq_factorial,Real.rpow_add hr,Real.rpow_one]
      have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
      field_simp
    · simp
  rw [he,integral_const_mul,hi,mul_one]

theorem Process.offset_moment (P : Process μ ℱ B) (hx : 0 < x) (n : ℕ) :
    (∫ z, z^n ∂(P.law x).map observedOffset) = (n.factorial:ℝ)/(2*x)^n := by
  rw [P.offset_law hx]
  exact exponential_nat_moment (by positivity) _

assert_kernel_only Process.offset_moment
end TetraStereo.Engine.RingSaddle.Wiener
