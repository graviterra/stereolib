import TetraStereo.Engine.RingRotorSplitKineticSolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Strict information loss from restricting the delayed path to a uniform grid -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Kinetic
open Wiener Sampled Missing Missing.OU Launch Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t : ℝ}

theorem shear_hyperbolic (t : ℝ) :
    (1-shear t^2)*sinh t = 2*shear t := by
  rw [shear,sinh_eq,exp_neg]
  have hp := exp_pos t
  field_simp
  ring

theorem strict_root (ht : 0 < t) : 1 < shear t * ceilingRoot t := by
  have h := hc ht
  have hh := bridge_variance_pos ht
  have h₁ : shear t < 1 := by
    rw [shear,div_lt_iff₀ (by positivity)]
    linarith [exp_pos (-t)]
  have he : (1-shear t^2) * t < 2*shear t :=
    (mul_lt_mul_of_pos_left (self_lt_sinh_iff.mpr ht) (by nlinarith : 0 < 1-shear t^2)).trans_eq
      (shear_hyperbolic t)
  have hz : 0 ≤ ceilingRoot t := sqrt_nonneg _
  apply (sq_lt_sq₀ zero_le_one (mul_nonneg h.le hz)).mp
  rw [one_pow,mul_pow,ceilingRoot,sq_sqrt (by positivity),← mul_div_assoc,
    lt_div_iff₀ hh]
  linarith

theorem diagonal (ht : 0 < t) : stepCost t 1 0 = costDiag t - 1 := by
  have h := hc ht
  have hh := bridge_variance_pos ht
  have hv : (0-exp (-t)*1)^2 / ((1-exp (-t)^2)/2) =
      1/(2*shear t) + shear t/2 - 1 := by
    have ha := exp_pos (-t)
    have hb : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
    have hc' : 0 < 1-exp (-t) := by linarith
    have hd : 0 < 1-exp (-t)^2 := by nlinarith
    rw [shear]
    field_simp
    ring
  rw [stepCost,hv,costDiag,ceilingRoot,sq_sqrt (by positivity)]
  field_simp
  ring

theorem grid_gap (ht : 0 < t) :
    stepCost t 1 0 - (ceilingRoot t - 1) =
      (shear t * ceilingRoot t - 1)^2 / (2*shear t) := by
  have h := hc ht
  rw [diagonal ht,costDiag]
  field_simp
  ring

theorem grid_lt_phase (ht : 0 < t) :
    ceilingRoot t - 1 < stepCost t 1 0 := by
  rw [← sub_pos,grid_gap ht]
  exact div_pos (pow_pos (sub_pos.mpr (strict_root ht)) _) (mul_pos (by norm_num) (hc ht))

assert_kernel_only grid_gap
assert_kernel_only grid_lt_phase
end TetraStereo.Engine.RingSaddle.Kinetic
