import TetraStereo.Engine.RingRotorSplitMatrixShell

/-! # Exact two-sided density and spatial rescaling -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust


structure Cusp where
  κ : ℝ
  small : 0 < κ
  large : κ < 2
  left : ℝ
  right : ℝ
  norm : ℝ
  hl : 0 < left
  hr : 0 < right
  hn : 0 < norm

namespace Cusp
variable (P : Cusp)

def rate (x : ℝ) := if x < 0 then P.left else P.right
def coefficient (x : ℝ) := P.norm * P.rate x ^ ((P.κ + 1) / 2)
def tangent (x : ℝ) := P.coefficient x * |x| ^ (P.κ-1)
def decay (h x : ℝ) := exp (-P.rate x * (h*x)^2)
def shape (h x : ℝ) := P.tangent x * P.decay h x
def law : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (P.shape 1 x))

lemma rate_pos (x : ℝ) : 0 < P.rate x := by
  unfold rate
  split
  · exact P.hl
  · exact P.hr

lemma coefficient_pos (x : ℝ) : 0 < P.coefficient x :=
  mul_pos P.hn (rpow_pos_of_pos (P.rate_pos _) _)

lemma shape_nonneg (h x : ℝ) : 0 ≤ P.shape h x :=
  mul_nonneg (mul_nonneg (P.coefficient_pos x).le (rpow_nonneg (abs_nonneg _) _))
    (exp_pos _).le

lemma shape_meas (h : ℝ) : Measurable (P.shape h) := by
  have hr : Measurable P.rate := Measurable.ite
    (measurableSet_lt measurable_id' measurable_const) measurable_const measurable_const
  unfold shape tangent coefficient decay
  fun_prop

lemma cap (x : ℝ) : P.coefficient x ≤ P.coefficient (-1) + P.coefficient 1 := by
  have hp := P.coefficient_pos (-1)
  have hq := P.coefficient_pos 1
  rcases lt_or_ge x 0 with h|h
  · have he : P.coefficient x = P.coefficient (-1) := by simp [coefficient,rate,h]
    exact he.le.trans (le_add_of_nonneg_right hq.le)
  · have he : P.coefficient x = P.coefficient 1 := by simp [coefficient,rate,not_lt.mpr h]
    exact he.le.trans (le_add_of_nonneg_left hp.le)

lemma upper (h x : ℝ) : P.shape h x ≤
    (P.coefficient (-1) + P.coefficient 1) * |x| ^ (P.κ-1) := by
  have he : P.decay h x ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (P.rate_pos x).le) (sq_nonneg _))
  exact (mul_le_of_le_one_right (mul_nonneg (P.coefficient_pos x).le
    (rpow_nonneg (abs_nonneg _) _)) he).trans
      (mul_le_mul_of_nonneg_right (P.cap x) (rpow_nonneg (abs_nonneg _) _))

theorem scale {h : ℝ} (hh : 0 < h) (x : ℝ) :
    P.shape 1 (h*x) = (h^P.κ / h) * P.shape h x := by
  have hr : P.rate (h*x) = P.rate x := by
    have he : h*x < 0 ↔ x < 0 := by
      rw [← mul_zero h, mul_lt_mul_iff_right₀ hh,mul_zero]
    simp only [rate,he]
  unfold shape tangent coefficient decay
  rw [hr,abs_mul,abs_of_pos hh,mul_rpow hh.le (abs_nonneg _),one_mul,rpow_sub hh,rpow_one]
  ring

assert_kernel_only scale
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
