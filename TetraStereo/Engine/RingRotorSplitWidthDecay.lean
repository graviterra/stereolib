import TetraStereo.Engine.RingRotorSplitWidthDiffusive
import TetraStereo.Engine.RingRotorSplitPower
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Stretched exponential bounds and summability -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {K c : ℝ}

theorem eventual_log {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, 2*log (n:ℝ) ≤ c * (n:ℝ)^r := by
  have ht := (isLittleO_log_rpow_atTop hr).bound (half_pos hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht] with n hn
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)] at hn
  linarith [le_abs_self (log (n:ℝ))]

theorem decay {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Summable (fun n : ℕ => exp (-c*(n:ℝ)^r)) := by
  have h : Summable (fun n : ℕ => (n:ℝ)^(-2:ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  apply h.of_norm_bounded_eventually_nat
  filter_upwards [eventual_log hc hr,eventually_gt_atTop 0] with n hn hn'
  dsimp
  rw [abs_of_nonneg (exp_pos _).le,rpow_def_of_pos (by positivity : (0:ℝ)<n) (-2)]
  exact exp_le_exp.mpr (by linarith)

theorem eventual_upper {E : ℕ → Set Ω}
    (hs : Summable fun n => μ.real (E n)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ E n := by
  apply ae_eventually_notMem
  have he (n : ℕ) : μ (E n) = (‖μ.real (E n)‖₊ : ℝ≥0∞) := by
    rw [← ofReal_measureReal (μ := μ) (s := E n)]
    simp [Real.nnnorm_of_nonneg measureReal_nonneg, ENNReal.ofReal]
    ext
    simp [measureReal_nonneg]
  simp_rw [he]
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)

assert_kernel_only decay
assert_kernel_only eventual_upper
end TetraStereo.Engine.RingSaddle.Width
