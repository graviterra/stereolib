import TetraStereo.Engine.RingRotorSplitMatrixPrimitive

/-! # Strict response of the compensated tent against a power or a jump -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

namespace Cusp
variable (P : Cusp) {F : ℝ → ℝ} {K M : ℝ}


open Tent

theorem tangent_integrable (hf : Continuous F) (hs : HasCompactSupport F) :
    Integrable (fun x => P.tangent x * F x) := by
  simpa [observed,shape,decay] using
    (P.observed_integrable hf hs 0 0).integral_prod_left

theorem tent_positive : 0 < ∫ x, P.tangent x * peak x := by
  have hp x : 0 ≤ P.tangent x * peak x :=
    mul_nonneg (mul_nonneg (P.coefficient_pos _).le (rpow_nonneg (abs_nonneg _) _)) (peak_nonneg x)
  refine (integral_pos_iff_support_of_nonneg hp
    (P.tangent_integrable continuous_peak peak_compact)).mpr ?_
  have hv : 0 < volume (Ioo (1:ℝ) 3) := by simp
  refine hv.trans_le (measure_mono ?_)
  intro x hx
  have hx' := zero_lt_one.trans hx.1
  have hh : 0 < peak x := lt_max_of_lt_left
    (sub_pos.mpr (abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩))
  exact (mul_pos (mul_pos (P.coefficient_pos _) (rpow_pos_of_pos
    (abs_pos.mpr hx'.ne') _)) hh).ne'

lemma contrast {t k : ℝ} (ht : 1 ≤ |t|) (hk : k ≠ 1)
    (he : ∀ x, 0 < t*x → P.tangent x = k * P.tangent (t*x)) :
    (∫ x, P.tangent x * diff t x) ≠ 0 := by
  let f := fun x => P.tangent x * peak x
  have hf : Integrable f := P.tangent_integrable continuous_peak peak_compact
  have hi := (hf.comp_mul_left' (nonzero ht)).const_mul (|t| * k)
  have hh : (fun x => P.tangent x * diff t x) =
      fun x => f x - (|t| * k) * f (t*x) := by
    funext x
    unfold f diff
    by_cases hz : peak (t*x) = 0
    · simp [hz]
    have hp := he x (zero_lt_one.trans (interior hz).1)
    rw [hp]
    ring
  rw [hh,integral_sub hf hi,integral_const_mul,Measure.integral_comp_mul_left,
    smul_eq_mul,abs_inv,← mul_assoc,mul_right_comm |t| k,mul_inv_cancel₀ (abs_ne_zero.mpr (nonzero ht)),
    one_mul,← one_sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hk)) P.tent_positive.ne'

theorem power_contrast (hk : P.κ ≠ 1) : (∫ x, P.tangent x * diff 2 x) ≠ 0 := by
  have hn : ((2:ℝ)^(P.κ-1))⁻¹ ≠ 1 := by
    rw [Ne,inv_eq_one,← rpow_zero 2, rpow_right_inj (by norm_num) (by norm_num),rpow_zero]
    exact sub_ne_zero.mpr hk
  refine P.contrast (by norm_num) hn ?_
  intro x hx
  have hp : 0 < x := by linarith
  have hc : P.coefficient (2*x) = P.coefficient x := by
    simp only [coefficient,rate,if_neg (not_lt.mpr hx.le),if_neg (not_lt.mpr hp.le)]
  have hr : 0 < (2:ℝ)^(P.κ-1) := by positivity
  rw [tangent,tangent,hc,abs_of_pos hp,abs_of_pos hx,mul_rpow (by norm_num) hp.le]
  field_simp

theorem jump_contrast (hk : P.κ = 1) (hj : P.left ≠ P.right) :
    (∫ x, P.tangent x * diff (-1) x) ≠ 0 := by
  have hn : P.left / P.right ≠ 1 := by rwa [Ne,div_eq_one_iff_eq P.hr.ne']
  refine P.contrast (by norm_num) hn ?_
  intro x hx
  have h := P.hr
  have hh : x < 0 := by linarith
  simp only [tangent,coefficient,rate,if_pos hh,if_neg (not_lt.mpr hx.le),hk,sub_self,rpow_zero,
    mul_one,show ((1:ℝ)+1)/2 = 1 by norm_num,rpow_one]
  field_simp

assert_kernel_only power_contrast
assert_kernel_only jump_contrast
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
