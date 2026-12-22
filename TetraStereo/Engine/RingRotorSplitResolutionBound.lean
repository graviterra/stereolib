import TetraStereo.Engine.RingRotorSplitBiasNewEquivalent

/-! # A uniform total variation modulus for the entire upper curve -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} [IsProbabilityMeasure μ]
open BrownianPath

theorem Process.upper_bound (P : Process μ ℱ B) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    {S : Set (Ioi (0:ℝ) → ℝ)} (hS : MeasurableSet S) :
    x * (P.curveLaw y).real S ≤ y * (P.curveLaw x).real S := by
  have hm := rangeCurve_meas.mono P.whole_sub le_rfl
  rw [Process.curveLaw,Process.curveLaw,map_measureReal_apply hm hS,map_measureReal_apply hm hS]
  have h := P.curve_order hx hxy (rangeCurve_meas hS)
  rw [div_le_div_iff₀ (hx.trans_le hxy) hx] at h
  linarith

/-- The probability gap is at most one minus the ratio of the drifts.
Both the event and its complement share the same likelihood bound. -/
theorem Process.tv_ratio (P : Process μ ℱ B) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    {S : Set (Ioi (0:ℝ) → ℝ)} (hS : MeasurableSet S) :
    |(P.curveLaw y).real S - (P.curveLaw x).real S| ≤ (y-x)/y := by
  have cut (A : Set (Ioi (0:ℝ) → ℝ)) (hA : MeasurableSet A) :
      (P.curveLaw y).real A - (P.curveLaw x).real A ≤ (y-x)/y := by
    apply (le_div_iff₀ (hx.trans_le hxy)).mpr
    have h := mul_le_mul_of_nonneg_left
      (show (P.curveLaw y).real A ≤ 1 from measureReal_le_one) (sub_nonneg.mpr hxy)
    linarith [P.upper_bound hx hxy hA]
  have h := cut _ hS.compl
  rw [probReal_compl_eq_one_sub hS,probReal_compl_eq_one_sub hS] at h
  exact abs_le.mpr ⟨by linarith,cut _ hS⟩

theorem Process.tv_one (P : Process μ ℱ B) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    {S : Set (Ioi (0:ℝ) → ℝ)} (hS : MeasurableSet S) :
    |(P.curveLaw y).real S - (P.curveLaw x).real S| ≤ |y-x| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (P.tv_ratio (zero_lt_one.trans_le hx) h hS).trans
      (div_le_self (sub_nonneg.mpr h) hy)
  · rw [abs_sub_comm,abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (P.tv_ratio (zero_lt_one.trans_le hy) h hS).trans
      (div_le_self (sub_nonneg.mpr h) hx)

assert_kernel_only Process.upper_bound
assert_kernel_only Process.tv_ratio
assert_kernel_only Process.tv_one
end TetraStereo.Engine.RingSaddle.Wiener
