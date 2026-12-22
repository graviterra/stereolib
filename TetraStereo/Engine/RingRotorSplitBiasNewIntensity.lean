import TetraStereo.Engine.RingRotorSplitBiasNewOccupiedMesh

/-! # The analytic kernel behind exact occupied-cell probabilities -/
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

open GridWeight

def turnKernel (x u : ℝ) := x^2 * Fisher.h (x*u)
def turnIntensity (x u : ℝ) := u * turnKernel x u

theorem turnIntensity_eq (x u : ℝ) : turnIntensity x u = x^2 * u / sinh (x*u)^2 := by
  unfold turnIntensity turnKernel Fisher.h
  ring

theorem turnKernel_nonneg (x u : ℝ) : 0 ≤ turnKernel x u := by
  unfold turnKernel Fisher.h
  positivity

theorem turnKernel_cont (hx : 0 < x) (hc : 0 < c) (hd : c < d) :
    ContinuousOn (turnKernel x) (uIcc c d) := by
  rw [uIcc_of_le hd.le]
  intro u hu
  have h := sinh_pos_iff.mpr (mul_pos hx (hc.trans_le hu.1))
  exact continuousWithinAt_const.mul (continuousWithinAt_const.div
    ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousWithinAt.pow 2) (pow_ne_zero 2 h.ne'))

theorem turnIntensity_int (hx : 0 < x) (hc : 0 < c) (hd : c < d) :
    IntervalIntegrable (turnIntensity x) volume c d :=
  (continuousOn_id.mul (turnKernel_cont hx hc hd)).intervalIntegrable

theorem turnKernel_integral (hx : 0 < x) (hc : 0 < c) (hd : c < d) :
    (∫ r in c..d, turnKernel x r) = cothScale x c - cothScale x d := by
  have hh (u : ℝ) (hu : u ∈ uIcc c d) :
      HasDerivAt (fun z => -cothScale x z) (turnKernel x u) u := by
    rw [uIcc_of_le hd.le] at hu
    have he := Fisher.deriv_c (mul_pos hx (hc.trans_le hu.1))
    convert ((he.comp u ((hasDerivAt_id' u).const_mul x)).const_mul x).neg using 1
    unfold turnKernel
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh
      (turnKernel_cont hx hc hd).intervalIntegrable]
  ring

theorem turnIntegral_bounds (hx : 0 < x) (hc : 0 < c) (hd : c < d) :
    (∫ r in c..d, turnIntensity x r) ∈ Icc
      (c * (cothScale x c - cothScale x d)) (d * (cothScale x c - cothScale x d)) := by
  have hi : IntervalIntegrable (turnKernel x) volume c d := (turnKernel_cont hx hc hd).intervalIntegrable
  have hj := turnIntensity_int hx hc hd
  rw [← turnKernel_integral hx hc hd,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  exact ⟨intervalIntegral.integral_mono_on hd.le (hi.const_mul _) hj
      (fun r hr => mul_le_mul_of_nonneg_right hr.1 (turnKernel_nonneg x r)),
    intervalIntegral.integral_mono_on hd.le hj (hi.const_mul _)
      (fun r hr => mul_le_mul_of_nonneg_right hr.2 (turnKernel_nonneg x r))⟩

assert_kernel_only turnIntegral_bounds
end TetraStereo.Engine.RingSaddle.Wiener
