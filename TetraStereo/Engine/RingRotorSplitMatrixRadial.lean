import TetraStereo.Engine.RingRotorSplitMatrixCusp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Uniform derivative bound for a square-root power density off the origin -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp


def radial (p a x : ℝ) := x^p * exp (-a*x^2)
def slope (p a x : ℝ) := x^(p-1) * ((p-2*(a*x^2))*exp (-a*x^2))

theorem radial_diff {x : ℝ} (hx : 0 < x) (p a : ℝ) :
    HasDerivAt (radial p a) (slope p a x) x := by
  have h : HasDerivAt (fun y : ℝ => -a*y^2) (-a*(2*x)) x := by
    simpa using ((hasDerivAt_id' x).pow 2).const_mul (-a)
  have he := (Real.hasDerivAt_rpow_const (p:=p) (Or.inl hx.ne')).mul h.exp
  refine he.congr_deriv ?_
  have ha : x^p = x^(p-1) * x := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  unfold slope
  rw [ha]
  ring

lemma decay_bound {x : ℝ} (hx : 0 ≤ x) (p : ℝ) :
    |(p-2*x)*exp (-x)| ≤ |p|+2 := by
  rw [abs_mul,abs_of_pos (exp_pos _),exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have hy := Real.add_one_le_exp x
  have ha := abs_sub p (2*x)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*x)] at ha
  refine ha.trans ?_
  linarith [mul_le_mul_of_nonneg_left (show 1 ≤ exp x by linarith) (abs_nonneg p)]

theorem radial_bound {x y p a : ℝ} (hx : 0 < x) (hy : x ≤ y) (hp : p ≤ 1) (ha : 0 ≤ a) :
    |radial p a y - radial p a x| ≤ (y-x) * (x^(p-1) * (|p|+2)) := by
  rcases hy.eq_or_lt with rfl|hy
  · simp
  have hc : ContinuousOn (radial p a) (Icc x y) := fun z hz =>
    (radial_diff (hx.trans_le hz.1) _ _).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ (slope p a) hy hc
    (fun z hz => radial_diff (hx.trans hz.1) _ _)
  rw [eq_div_iff (sub_pos.mpr hy).ne'] at he
  rw [← he,abs_mul,abs_of_pos (sub_pos.mpr hy),mul_comm,slope,neg_mul,abs_mul,
    abs_of_pos (rpow_pos_of_pos (hx.trans hz.1) _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (rpow_le_rpow_of_nonpos hx hz.1.le (sub_nonpos.mpr hp))
    (decay_bound (x:=a*z^2) (by positivity) p) (abs_nonneg _) (by positivity)) (sub_nonneg.mpr hy.le)

assert_kernel_only radial_bound
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
