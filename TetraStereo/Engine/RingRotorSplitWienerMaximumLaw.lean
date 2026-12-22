import TetraStereo.Engine.RingRotorSplitWienerMaximum

/-!
# Orientation-specific earlier transforms and the physical maximum time
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {c d : ℝ}

theorem transform_int {X : Ω → ℝ} (hm : AEMeasurable X μ) (hp : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    {s : ℝ} (hs : 0 < s) : Integrable (fun ω => exp (-(s*X ω))) μ := by
  apply Integrable.of_bound ((aemeasurable_const.mul hm).neg.exp).aestronglyMeasurable 1
  filter_upwards [hp] with ω hw
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hs.le hw)

theorem Process.early_split_transform (H : Process μ ℱ B) {s : ℝ} (hs : 0 < s) :
    (∫ ω in finishUp B 1, exp (-(s*unitEarlier B ω)) ∂μ) = tanh (√(2*s)/2)/√(2*s) ∧
    (∫ ω in (finishUp B 1)ᶜ, exp (-(s*unitEarlier B ω)) ∂μ) = tanh (√(2*s)/2)/√(2*s) := by
  have h := halves (H.up_meas 1) H.early_meas H.early_split_law
    (f := fun t => exp (-(s*t))) (by fun_prop)
    (transform_int H.early_meas (H.read_early.mono fun _ hw => hw.2) hs)
  rw [H.early_closed hs] at h
  exact ⟨h.1.trans (by ring),h.2.trans (by ring)⟩

theorem Process.maximum_transform (H : Process μ ℱ B) {s : ℝ} (hs : 0 < s) :
    (∫ ω, exp (-(s*unitMaximumTime B ω)) ∂μ) =
      1/(1+cosh (√(2*s))) + tanh (√(2*s)/2)/√(2*s) := by
  have h := (H.maximum_test (f := fun t => exp (-(s*t))) (by fun_prop)
    (transform_int (H.time_meas 1).aemeasurable (H.path.mono fun _ hw => hw.hit_nonneg 1) hs)
    (transform_int H.early_meas (H.read_early.mono fun _ hw => hw.2) hs)).2
  rw [h,H.laplace zero_lt_one hs,H.early_closed hs,mul_one]
  ring

assert_kernel_only Process.early_split_transform
assert_kernel_only Process.maximum_transform
end TetraStereo.Engine.RingSaddle.Wiener
