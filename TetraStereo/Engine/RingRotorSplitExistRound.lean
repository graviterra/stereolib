import TetraStereo.Engine.RingRotorSplitWienerProcess

/-! # A simultaneous monotone rational approximation on the clamped half-line -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace TetraStereo.Engine.RingSaddle.Wiener.Construction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def grid (n : ℕ) (t : ℝ) : ℚ := (⌊max t 0 * (n:ℝ)⌋₊ : ℚ) / n

theorem grid_nonneg (n : ℕ) (t : ℝ) : 0 ≤ grid n t := by unfold grid; positivity

theorem grid_mono (n : ℕ) : Monotone (grid n) := by
  intro a b hab
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Nat.floor_mono (mul_le_mul_of_nonneg_right (max_le_max hab le_rfl)
    (Nat.cast_nonneg (α := ℝ) n))

theorem grid_limit (t : ℝ) :
    Tendsto (fun n => (grid n t:ℝ)) atTop (𝓝 (max t 0)) := by
  simpa [Function.comp_def,grid] using
    (tendsto_nat_floor_mul_div_atTop (le_max_right t 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

assert_kernel_only grid_limit
end TetraStereo.Engine.RingSaddle.Wiener.Construction
