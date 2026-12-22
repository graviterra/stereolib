import TetraStereo.Engine.RingRotorSplitBiasNewMode

/-! # Normalized likelihood on a finite range window -/
set_option autoImplicit false
noncomputable section
open Real
namespace TetraStereo.Engine.RingSaddle.Clock

variable {ι : Type*} {a : ι → ℝ} {x y z c u : ℝ}

/-- Divide the density by the drift. The terminal factor is separated
from the remaining clock, whose exponential modes are indexed by a. -/
def likelihoodScale (c u : ℝ) (a : ι → ℝ) (x : ℝ) :=
  2*c * exp (x*(u-c)) * lap a (x^2/2) / edge x c

theorem likelihoodScale_eq (hx : 0 < x) (hc : 0 < c) (u : ℝ) (a : ι → ℝ) :
    likelihoodScale c u a x = ((x*c/sinh (x*c)) * lap a (x^2/2) * exp (x*u)) / x := by
  have he : exp (x*c) * edge x c = 2*sinh (x*c) := by
    rw [edge,mul_sub,mul_one,← exp_add,show x*c + -(2*x*c) = -(x*c) by ring,sinh_eq]
    ring
  have hp := edge_pos hx hc
  have hs : sinh (x*c) = exp (x*c) * edge x c / 2 := by linarith
  rw [likelihoodScale, mul_sub x u c, exp_sub,hs]
  field_simp

theorem likelihoodScale_pos (hx : 0 < x) (hc : 0 < c) (u : ℝ) (a : ι → ℝ) :
    0 < likelihoodScale c u a x := by
  have h := edge_pos hx hc
  unfold likelihoodScale lap
  positivity

theorem likelihoodScale_anti (ha : ∀ i, 0 ≤ a i) (h : Summable a)
    (hx : 0 < x) (hxy : x ≤ y) (hc : 0 < c) (hu : u ≤ c) :
    likelihoodScale c u a y ≤ likelihoodScale c u a x := by
  have hp₁ : 0 < lap a (x^2/2) := exp_pos _
  have hp : 0 < lap a (y^2/2) := exp_pos _
  refine div_le_div₀ (by positivity) ?_ (edge_pos hx hc) (edge_mono hxy hc)
  apply mul_le_mul _ (lap_anti ha h (by positivity)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y+x by linarith)]))
    hp.le (by positivity)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_right hxy (sub_nonpos.mpr hu))) (by positivity)

theorem likelihoodScale_mid (ha : ∀ i, 0 ≤ a i) (h : Summable a)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hm : 2*z^2 = x^2+y^2) (hc : 0 < c) (hu : u ≤ c) :
    likelihoodScale c u a z ^ 2 ≤ likelihoodScale c u a x * likelihoodScale c u a y := by
  have hm' : x+y ≤ 2*z := by nlinarith [sq_nonneg (x-y)]
  have hL : lap a (z^2/2) ^ 2 ≤ lap a (x^2/2) * lap a (y^2/2) :=
    lap_mid ha h (by positivity) (by positivity) (by positivity) (by linarith)
  have hE : exp (z*(u-c)) ^ 2 ≤ exp (x*(u-c)) * exp (y*(u-c)) := by
    rw [sq,← exp_add,← exp_add,exp_le_exp,← two_mul,← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonpos_right hm' (sub_nonpos.mpr hu)
  have hx' := edge_pos hx hc
  have hy' := edge_pos hy hc
  have hl : 0 < lap a (x^2/2) := exp_pos _
  have hr : 0 < lap a (y^2/2) := exp_pos _
  unfold likelihoodScale
  rw [div_pow,div_mul_div_comm]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (edge_mid hx hy hc hm')
  simp only [mul_pow]
  convert mul_le_mul_of_nonneg_left (mul_le_mul hE hL (sq_nonneg _) (by positivity))
    (sq_nonneg (2*c)) using 1 <;> ring

assert_kernel_only likelihoodScale_anti
assert_kernel_only likelihoodScale_mid
end TetraStereo.Engine.RingSaddle.Clock
