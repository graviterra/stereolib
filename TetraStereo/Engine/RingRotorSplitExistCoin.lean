import TetraStereo.Engine.RingRotorSplitWidthMoments
import Mathlib.Probability.Independence.InfinitePi

/-! # A common bounded iid input for uniqueness of the path-space limit -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace TetraStereo.Engine.RingSaddle.Wiener.Construction

def coin : Measure ℝ :=
  (2:ℝ≥0∞)⁻¹ • Measure.dirac (-1) + (2:ℝ≥0∞)⁻¹ • Measure.dirac 1

instance coin_probability : IsProbabilityMeasure coin :=
  ⟨by simp [coin,ENNReal.inv_two_add_inv_two]⟩

theorem coin_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂coin) = (2:ℝ)⁻¹ * f (-1) + (2:ℝ)⁻¹ * f 1 := by
  have h (x : ℝ) : Integrable f ((2:ℝ≥0∞)⁻¹ • Measure.dirac x) :=
    (integrable_dirac enorm_lt_top).smul_measure (by simp)
  rw [coin,integral_add_measure (h _) (h _)]
  simp [integral_smul_measure,smul_eq_mul]

abbrev flips := Measure.infinitePi fun _ : ℕ => coin

theorem coin_walk : Width.WalkLaw flips (fun i ω => ω i) 1 := by
  have hm (i : ℕ) : flips.map (fun ω => ω i) = coin := Measure.infinitePi_map_eval _ _
  have h0 : Measurable (fun ω : ℕ → ℝ => ω 0) := measurable_pi_apply _
  have hz : (∫ ω, ω 0 ∂flips) = 0 := by
    rw [← integral_map (h0.aemeasurable (μ := flips)) (f := fun x : ℝ => x) (by fun_prop),hm]
    norm_num [coin_integral]
  refine ⟨measurable_pi_apply,?_,fun i => ⟨(measurable_pi_apply i).aemeasurable,
    (measurable_pi_apply 0).aemeasurable,(hm i).trans (hm 0).symm⟩,?_,hz,?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => coin)
      (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  · refine ae_of_ae_map (p := fun z : ℝ => |z| ≤ 1) (h0.aemeasurable (μ := flips)) ?_
    rw [hm]
    simp [coin]
  rw [variance_of_integral_eq_zero (measurable_pi_apply 0).aemeasurable hz,
    ← integral_map (h0.aemeasurable (μ := flips)) (f := fun x : ℝ => x^2)
      (by fun_prop),hm]
  norm_num [coin_integral]

assert_kernel_only coin_walk
end TetraStereo.Engine.RingSaddle.Wiener.Construction
