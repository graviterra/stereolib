import TetraStereo.Engine.RingRotorSplitMatrixBudget

/-! # A single shrinking scale with infinitesimal shifts, negligible smoothing and divergent information -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {C : ℝ}


open Real Power

structure Window (κ : ℝ) (d s h : ℕ → ℝ) : Prop where
  positive : ∀ n, 0 < h n
  small : Tendsto h atTop (𝓝 0)
  unit : ∀ n, |d n / h n| ≤ 1
  vanishes : Tendsto (fun n => d n / h n) atTop (𝓝 0)
  smooth : Tendsto (fun n => s n / h n) atTop (𝓝 0)
  information : ¬ Summable (fun n => (d n / h n)^2 * h n ^ κ)

variable {κ : ℝ} {d s : ℕ → ℝ}

theorem window (hk : 0 ≤ κ) (hd : ∀ n, d n ≠ 0) (hs : ∀ n, 0 ≤ s n)
    (ht : Tendsto d atTop (𝓝 0)) (hu : Tendsto s atTop (𝓝 0))
    (hw : ¬ Summable (fun n => cost κ (s n) (d n))) :
    ∃ h, Window κ d s h := by
  let r := fun n => s n + |d n|
  have hr n : 0 < r n := add_pos_of_nonneg_of_pos (hs n) (abs_pos.mpr (hd n))
  have hl : Tendsto r atTop (𝓝 0) := by simpa using hu.add ht.abs
  obtain ⟨L,h₁,h₂,h₃,h₄⟩ := enlarge hr hl (fun n => cost_nonneg (hs n) κ (d n)) hw
  have hL n := zero_lt_one.trans_le (h₁ n)
  have he (n) : |d n / (L n * r n)| ≤ (L n)⁻¹ := by
    rw [abs_div,abs_of_pos (mul_pos (hL n) (hr n)),div_le_iff₀ (mul_pos (hL n) (hr n)),
      inv_mul_cancel_left₀ (hL n).ne']
    exact le_add_of_nonneg_left (hs n)
  refine ⟨fun n => L n * r n,fun n => mul_pos (hL n) (hr n),h₃,fun n =>
    (he n).trans (inv_le_one_of_one_le₀ (h₁ n)),?_,?_,?_⟩
  · exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact he n)
      h₂.inv_tendsto_atTop
  · apply squeeze_zero (fun n => div_nonneg (hs n) (mul_pos (hL n) (hr n)).le)
      _ h₂.inv_tendsto_atTop
    intro n
    rw [Pi.inv_apply,div_le_iff₀ (mul_pos (hL n) (hr n)),inv_mul_cancel_left₀ (hL n).ne']
    exact le_add_of_nonneg_right (abs_nonneg _)
  intro hn
  refine h₄ (Summable.of_nonneg_of_le
    (fun n => div_nonneg (cost_nonneg (hs n) _ _) (sq_nonneg _)) (fun n => ?_) hn)
  change (d n ^ 2 / r n ^ (2-κ)) / L n ^ 2 ≤ _
  have hx := rpow_pos_of_pos (hr n) κ
  have hp := hr n
  have hq := hL n
  rw [rpow_sub hp,rpow_two,mul_rpow hq.le hp.le]
  have hi := one_le_rpow (h₁ n) hk
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg (d n))]

assert_kernel_only window
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
