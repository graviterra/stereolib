import TetraStereo.Engine.RingRotorSplitMatrixCentralCompact
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Quadratic characteristic-function expansion with a uniform cubic remainder -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {K : ℝ}

namespace WalkLaw

def wave (s x : ℝ) : ℂ := Complex.exp ((s : ℂ)*x*Complex.I)

def approx (s x : ℝ) : ℂ :=
  1 + ((s:ℂ)*Complex.I)*x - ((s:ℂ)^2/2) * ((x^2 : ℝ) : ℂ)

theorem taylor (s x : ℝ) (hx : |x| ≤ K) :
    ‖wave s x - approx s x‖ ≤ (|s| * K)^3 * exp (|s| * K) := by
  let z := (s : ℂ)*x*Complex.I
  have he : approx s x = ∑ m ∈ Finset.range 3, z ^ m / m.factorial := by
    norm_num [Finset.sum_range_succ,Nat.factorial,approx,z,mul_pow,Complex.I_sq]
    ring
  have hz : ‖z‖ ≤ |s| * K := by
    simp only [z,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hk : 0 ≤ K := (abs_nonneg x).trans hx
  rw [he]
  exact (Complex.norm_exp_sub_sum_le_norm_mul_exp z 3).trans (by gcongr)

variable (h : WalkLaw μ X K)
include h

theorem approx_mean (s : ℝ) :
    Integrable (fun ω => approx s (X 0 ω)) μ ∧
    (∫ ω, approx s (X 0 ω) ∂μ) = 1 - ((s:ℂ)^2/2) * (variance (X 0) μ : ℂ) := by
  have hi : Integrable (X 0) μ := (h.lp 0).integrable (by norm_num)
  have hj : Integrable (fun ω => X 0 ω ^ 2) μ := (h.lp 0).integrable_sq
  have ha : Integrable (fun ω => 1 + ((s:ℂ)*Complex.I)*(X 0 ω:ℂ)) μ :=
    (integrable_const 1).add (hi.ofReal.const_mul _)
  have hb := hj.ofReal.const_mul ((s:ℂ)^2/2)
  refine ⟨ha.sub hb,?_⟩
  unfold approx
  erw [integral_sub ha hb, integral_add (integrable_const _) (hi.ofReal.const_mul _),
    integral_const_mul,integral_const_mul,integral_complex_ofReal,integral_complex_ofReal,
    variance_eq_integral (h.meas 0).aemeasurable]
  simp [h.center]
  left
  simp_rw [← Complex.ofReal_pow]
  exact integral_complex_ofReal

theorem wave_bound (s : ℝ) :
    ‖charFun (μ.map (X 0)) s - (1 - ((s:ℂ)^2/2) * (variance (X 0) μ : ℂ))‖ ≤
    (|s| * K)^3 * exp (|s| * K) := by
  have hm : Measurable (wave s) := by unfold wave; fun_prop
  have hi : Integrable (fun ω => wave s (X 0 ω)) μ := by
    refine Integrable.of_bound (hm.comp (h.meas 0)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    rw [wave,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  obtain ⟨ha,hb⟩ := h.approx_mean s
  erw [charFun_apply_real,integral_map (h.meas 0).aemeasurable hm.aestronglyMeasurable,
    ← hb,← integral_sub hi ha]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (hi.sub ha).norm (integrable_const ((|s| * K)^3 * exp (|s| * K))) ?_).trans_eq ?_
  · filter_upwards [h.support] with ω hω
    exact taylor s _ hω
  simp

assert_kernel_only wave_bound
end WalkLaw
end TetraStereo.Engine.RingSaddle.Width
