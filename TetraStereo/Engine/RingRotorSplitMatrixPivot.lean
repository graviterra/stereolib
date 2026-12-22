import TetraStereo.Engine.RingRotorSplitMatrixJoint

/-! # The largest coordinate of the exact exposure as a scalar observation -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

variable (S : Model (Fin 2))

def pivot (a : Plane) (n : ℕ) : Fin 2 :=
  if |S.T (n+1) a 0| < |S.T (n+1) a 1| then 1 else 0

def base (a : Plane) (n : ℕ) := S.T (n+1) a (S.pivot a n)

def readRow (a : Plane) (n : ℕ) : Plane →L[ℝ] ℝ :=
  (S.base a n)⁻¹ • ((EuclideanSpace.proj (S.pivot a n)).comp (S.T (n+1)))

lemma pivot_max (a : Plane) (n : ℕ) (i : Fin 2) : |S.T (n+1) a i| ≤ |S.base a n| := by
  unfold base pivot
  by_cases h : |S.T (n+1) a 0| < |S.T (n+1) a 1|
  · rw [if_pos h]; fin_cases i <;> first | exact h.le | exact le_rfl
  · rw [if_neg h]; fin_cases i <;> first | exact le_of_not_gt h | exact le_rfl

lemma pivot_bound (a : Plane) (n : ℕ) : ‖S.T (n+1) a‖ ≤ 2 * |S.base a n| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) (S.pivot_max a n 0) 2,
    pow_le_pow_left₀ (abs_nonneg _) (S.pivot_max a n 1) 2]

lemma readRow_eval (a x : Plane) (n : ℕ) :
    S.readRow a n x = S.T (n+1) x (S.pivot a n) / S.base a n := by
  simp [readRow,div_eq_inv_mul]

namespace Planar
variable {S} (H : S.Planar ρ α σ axis) (ha : a ≠ 0)
include H

lemma lower (n : ℕ) (x : Plane) :
    α * ‖S.P n x‖ ≤ σ * ‖S.T (n+1) x‖ := by
  have he := H.exposure_energy n x
  have hσ := H.amplitude
  have hρ := H.positive
  have hα := H.friction
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+ρ)
  rw [he]
  nlinarith [show 0 ≤ 2*α*ρ * ‖S.P n x‖^2 by positivity,
    show 0 ≤ (1+ρ+2*α)*‖S.P (n+1) x‖^2 by positivity]

lemma pivot_lower (n : ℕ) :
    α * ‖S.P n a‖ ≤ 2*σ*|S.base a n| := by
  have ht := (H.lower n a).trans
    (mul_le_mul_of_nonneg_left (S.pivot_bound a n) H.amplitude.le)
  linarith

include ha
lemma pivot_pos (n : ℕ) : 0 < |S.base a n| := by
  have hp := (mul_pos H.friction (H.nonzero n ha)).trans_le (H.pivot_lower n (a := a))
  exact pos_of_mul_pos_right hp (mul_pos (by norm_num) H.amplitude).le

lemma read_self (n : ℕ) : S.readRow a n a = 1 := by
  rw [readRow_eval]
  exact div_self (abs_pos.mp (H.pivot_pos ha n))

lemma readBound (n : ℕ) (x : Plane) :
    |S.readRow a n x| ≤ (2*(1+α)/α) * S.relative a x n := by
  have ht := H.exposure_bound n x
  have hh : |S.T (n+1) x (S.pivot a n)| ≤ ‖S.T (n+1) x‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (S.T (n+1) x) (S.pivot a n)
  have hb := H.pivot_lower n (a := a)
  have hσ := H.amplitude
  have hα := H.friction
  have hp := H.nonzero n ha
  have hq := H.pivot_pos ha n
  rw [S.readRow_eval,abs_div]
  refine (div_le_div_of_nonneg_right (hh.trans ht) hq.le).trans ?_
  unfold relative
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (1+α) * ‖S.P n x‖ by positivity)]

assert_kernel_only read_self
assert_kernel_only readBound
end Planar
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
