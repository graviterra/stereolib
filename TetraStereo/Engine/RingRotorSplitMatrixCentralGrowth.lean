import TetraStereo.Engine.RingRotorSplitMatrixCentralTaylor

/-! # Raising the small-frequency estimate to the block length -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {K : ℝ}

namespace WalkLaw

def freq (t v : ℝ) (n : ℕ) := t/√(n*v)

theorem freq_sq (t : ℝ) {v : ℝ} (hv : 0 < v) {n : ℕ} (hn : 0 < n) :
    (n:ℝ) * freq t v n ^ 2 * v = t^2 := by
  rw [freq,div_pow,sq_sqrt (by positivity)]
  field_simp

theorem small (t K : ℝ) {v : ℝ} (hv : 0 < v) :
    Tendsto (fun n : ℕ => (n:ℝ) * ((|freq t v n| * K)^3 * exp (|freq t v n| * K)))
      atTop (𝓝 0) := by
  have hu : Tendsto (freq t v) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hv))
  have hw := ((hu.abs.mul_const K).rexp.mul hu.abs).const_mul (t^2/v*K^3)
  simp only [abs_zero,mul_zero] at hw
  refine hw.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hq : t^2/v = (n:ℝ) * |freq t v n|^2 := by
    rw [sq_abs,div_eq_iff hv.ne']
    exact (freq_sq t hv hn).symm
  rw [hq]
  ring

variable (h : WalkLaw μ X K)
include h

theorem exponent (t : ℝ) :
    Tendsto (fun n : ℕ => (n:ℂ) *
      (charFun (μ.map (X 0)) (freq t (variance (X 0) μ) n) - 1))
      atTop (𝓝 (-(t:ℂ)^2/2)) := by
  let v := variance (X 0) μ
  have hv : 0 < v := h.positive
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (small t K hv)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let s := freq t v n
  have he : (n:ℂ) * (s:ℂ)^2 * v = (t:ℂ)^2 := by
    exact_mod_cast freq_sq t hv hn
  have hr (z : ℂ) : (n:ℂ) * (z - 1) - (-(t:ℂ)^2/2) =
      (n:ℂ) * (z - (1 - ((s:ℂ)^2/2) * v)) := by
    rw [← he]
    ring
  rw [hr,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (h.wave_bound s) (by positivity)

theorem characteristic (t : ℝ) :
    Tendsto (fun n : ℕ => charFun (μ.map (X 0)) (freq t (variance (X 0) μ) n) ^ n)
      atTop (𝓝 (charFun Launch.normal t)) := by
  have he := Complex.tendsto_one_add_pow_exp_of_tendsto (h.exponent t)
  simpa [Launch.normal,charFun_gaussianReal,neg_div] using he

assert_kernel_only characteristic
end WalkLaw
end TetraStereo.Engine.RingSaddle.Width
