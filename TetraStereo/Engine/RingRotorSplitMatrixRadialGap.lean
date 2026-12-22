import TetraStereo.Engine.RingRotorSplitMatrixUnclip

/-! # Integrated bounds for the three scaled square-root losses -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp

variable (P : Cusp)


def gap (F : ℝ → ℝ) (u x : ℝ) := (F (x+u)-F x)^2

lemma gap_meas {F : ℝ → ℝ} (hF : Measurable F) (u : ℝ) : Measurable (gap F u) := by
  unfold gap
  fun_prop

lemma root_meas (h : ℝ) : Measurable (P.root h) := (P.shape_meas h).sqrt

lemma outer_meas (h : ℝ) : Measurable (P.outer h) := by
  have he := P.root_meas h
  unfold outer wing
  fun_prop

theorem root_gap (h : ℝ) {u : ℝ} (hu : |u| ≤ 1) :
    Integrable (gap (P.root h) u) ∧
    (∫ x, gap (P.root h) u x) ≤ P.tariff * P.toll := by
  refine P.integrate (u:=u) (gap_meas (P.root_meas h) u) (fun _ => sq_nonneg _) ?_
  intro x
  exact P.root_diff h (by rwa [add_sub_cancel_left])

theorem outer_gap (h : ℝ) {u : ℝ} (hu : |u| ≤ 1) :
    Integrable (gap (P.outer h) u) ∧
    (∫ x, gap (P.outer h) u x) ≤ u^2 * P.price * P.toll := by
  refine P.integrate (u:=u) (gap_meas (P.outer_meas h) u) (fun _ => sq_nonneg _) ?_
  intro x
  simpa only [add_sub_cancel_left,gap] using
    P.outer_diff h (x:=x) (y:=x+u) (by rwa [add_sub_cancel_left])

theorem inner_gap (h : ℝ) :
    Integrable (P.inner h) ∧ (∫ x, P.inner h x) ≤ (5*P.mass) * P.toll := by
  have hm : Measurable (P.inner h) := (P.shape_meas h).sub ((P.outer_meas h).pow_const 2)
  refine P.integrate (u:=0) hm (fun x => (P.inner_bound h x).1) ?_
  intro x
  exact (P.inner_bound h x).2.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (shell_nonneg _ _)) (by have := P.mass_pos; positivity))

assert_kernel_only root_gap
assert_kernel_only outer_gap
assert_kernel_only inner_gap
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
