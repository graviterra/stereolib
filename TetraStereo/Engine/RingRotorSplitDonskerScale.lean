import TetraStereo.Engine.RingRotorSplitDonskerLine

/-! # Rounding a positive terminal time upward to an integer number of clock steps -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

variable {T : ℝ} {a : ℕ → ℝ}

def steps (v T L : ℝ) : ℕ := ⌈T*L^2/v⌉₊

lemma duration_top (hT : 0 < T) (hv : 0 < v) (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => T*a n^2/v) atTop atTop :=
  (((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ha).const_mul_atTop hT).atTop_div_const hv

lemma steps_top (hT : 0 < T) (hv : 0 < v) (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => steps v T (a n)) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (duration_top hT hv ha)

lemma fraction_limit (hT : 0 < T) (hv : 0 < v) (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => T*a n^2/v/steps v T (a n)) atTop (𝓝 1) := by
  simpa only [Function.comp_def,steps,inv_div,inv_one] using
    (tendsto_nat_ceil_div_atTop.comp (duration_top hT hv ha)).inv₀ one_ne_zero

lemma size_limit (hT : 0 < T) (hv : 0 < v) (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => √(steps v T (a n)*v)/a n) atTop (𝓝 (√T)) := by
  have h := ((tendsto_nat_ceil_div_atTop.comp (duration_top hT hv ha)).mul_const T).sqrt
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n hn
  have he : (↑⌈T*a n^2/v⌉₊ : ℝ) / (T*a n^2/v) * T = steps v T (a n)*v/(a n)^2 := by
    unfold steps
    field_simp
  simp only [Function.comp_apply,he,sqrt_div (show 0 ≤ steps v T (a n)*v by positivity),
    sqrt_sq hn.le]

assert_kernel_only size_limit
assert_kernel_only fraction_limit
end TetraStereo.Engine.RingSaddle.Width
