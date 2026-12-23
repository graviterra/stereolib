import TetraStereo.Engine.RingRotorSplitBiasNewFLower

/-! # Pointwise exponential bound for a robust test of two densities -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

def contest (p q : ℝ) := ((√q-√p)/(√q+√p))/32

theorem contest_flip (p q : ℝ) : contest q p = -contest p q := by
  unfold contest
  rw [add_comm (√p),← neg_sub,neg_div,neg_div]

private theorem wedge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(b-a)/(b+a)| ≤ 1 := by
  by_cases h : b+a=0
  · simp [h]
  rw [abs_div,abs_of_nonneg (add_nonneg hb ha),div_le_iff₀ (lt_of_le_of_ne
    (add_nonneg hb ha) (Ne.symm h)),abs_le]
  constructor <;> linarith

theorem contest_abs (p q : ℝ) : |contest p q| ≤ 1 := by
  unfold contest
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<32)]
  linarith [wedge (sqrt_nonneg p) (sqrt_nonneg q)]

private theorem point_exp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) :
    let u := (b-a)/(b+a)
    exp (u/32)*c^2 ≤ c^2 + (b^2-a^2)/128 + (c-a)^2/2 - (b-a)^2/512 := by
  intro u
  have hu : |u| ≤ 1 := wedge ha hb
  have he : u * (b+a) = b-a := by
    by_cases h : b+a = 0
    · rw [h,mul_zero]; linarith
    exact div_mul_cancel₀ _ h
  have h₀ : u*a^2 ≤ (b^2-a^2)/4 - (b-a)^2/4 := by
    have hp := mul_nonneg (mul_nonneg ha (add_nonneg hb ha)) (sq_nonneg u)
    linarith only [hp,congrArg (fun z : ℝ => a*z) he,congrArg (fun z : ℝ => a*u*z) he]
  have h₁ : (u*a)^2 ≤ (b-a)^2 := by
    rw [← he,mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have h₂ : u*(c-a)^2 ≤ (c-a)^2 :=
    mul_le_of_le_one_left (sq_nonneg _) ((le_abs_self _).trans hu)
  have h₃ : (u*(c-a))^2 ≤ (c-a)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [sq_abs u,abs_nonneg u])
  have h₄ : u*c^2 ≤ (b^2-a^2)/4 - (b-a)^2/8 + 9*(c-a)^2 := by
    linarith only [h₀,h₁,h₂,sq_nonneg (u*a - 8*(c-a))]
  have h₅ : (u*c)^2 ≤ 2*(b-a)^2+2*(c-a)^2 := by
    linarith only [h₁,h₃,sq_nonneg (u*a - u*(c-a))]
  have h₆ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |u/32| ≤ 1 by rw [abs_div]; norm_num; linarith))).2
  linarith only [mul_le_mul_of_nonneg_right h₆ (sq_nonneg c),h₄,h₅,sq_nonneg (c-a)]

theorem contest_point {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    exp (contest p q)*r ≤ r + (q-p)/128 + (√r-√p)^2/2 - (√q-√p)^2/512 := by
  simpa only [contest,sq_sqrt hp,sq_sqrt hq,sq_sqrt hr] using
    point_exp (sqrt_nonneg p) (sqrt_nonneg q) (√r)

assert_kernel_only contest_point
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
