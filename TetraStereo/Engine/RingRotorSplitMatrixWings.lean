import TetraStereo.Engine.RingRotorSplitMatrixWing

/-! # Global translation inequalities with a square-root cutoff -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp

variable (P : Cusp)


def price := 2 * (P.factor + 5 * P.mass)
lemma price_pos : 0 < P.price := by
  have := P.factor_pos
  have := P.mass_pos
  unfold price
  positivity

lemma add_est {a b r s : ℝ} (ha : a^2 ≤ r) (hb : b^2 ≤ s) :
    (a+b)^2 ≤ 2*(r+s) := by nlinarith [sq_nonneg (a-b)]

lemma price_bound {x y a b : ℝ} (ha : a^2 ≤ (y-x)^2 * P.factor * shell P.κ x)
    (hb : b^2 ≤ (y-x)^2 * (5*P.mass) * shell P.κ y) :
    (a+b)^2 ≤ (y-x)^2 * P.price * (shell P.κ x + shell P.κ y) := by
  refine (add_est ha hb).trans ?_
  have h₁ := mul_nonneg (sq_nonneg (y-x)) (mul_nonneg P.factor_pos.le (shell_nonneg P.κ y))
  have h₂ := mul_nonneg (sq_nonneg (y-x)) (mul_nonneg P.mass_pos.le (shell_nonneg P.κ x))
  unfold price
  linarith

lemma clip_gap (h : ℝ) {x y : ℝ} (hx : |y-x| ≤ 1) :
    ((wing y - wing x)*P.root h y)^2 ≤ (y-x)^2 * (5*P.mass) * shell P.κ y := by
  rcases le_or_gt |y| 2 with hy|hy
  · have hu : |wing y-wing x| ≤ |y-x| := (abs_min_sub_min_le_max |y| 1 |x| 1).trans
      (max_le (abs_abs_sub_abs_le_abs_sub _ _) (by simp))
    have he := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs,sq_abs] at he
    rw [mul_pow,mul_assoc ((y-x)^2)]
    exact mul_le_mul he (P.root_small h hy) (sq_nonneg _) (sq_nonneg _)
  have hh : 1 ≤ |x| := by linarith [abs_sub_abs_le_abs_sub y x]
  rw [wing,wing,min_eq_right hh,min_eq_right (by linarith : 1 ≤ |y|),sub_self,zero_mul,
    zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (by have := P.mass_pos; positivity)) (shell_nonneg _ _)

lemma ordered (h : ℝ) {x y : ℝ} (hd : |y-x| ≤ 1) (hy : |x| ≤ |y|) :
    (P.outer h y - P.outer h x)^2 ≤
      (y-x)^2 * P.price * (shell P.κ x + shell P.κ y) := by
  by_cases h₀ : |y| ≤ |y-x|
  · have hp := P.factor_pos
    have hu (z : ℝ) (hz : |z| ≤ |y-x|) :
        (P.outer h z)^2 ≤ (y-x)^2 * (5*P.mass) * shell P.κ z := by
      rw [outer,mul_pow,mul_assoc ((y-x)^2)]
      apply mul_le_mul _ (P.root_small h (hz.trans (hd.trans (by norm_num)))) (sq_nonneg _) (sq_nonneg _)
      rw [← sq_abs (y-x)]
      exact pow_le_pow_left₀ (wing_bounds z).1 ((min_le_left _ _).trans hz) 2
    have hu' := add_est (hu y h₀) (show (-P.outer h x)^2 ≤ (y-x)^2 * (5*P.mass) * shell P.κ x by rw [neg_sq]; exact hu x (hy.trans h₀))
    rw [sub_eq_add_neg]
    refine hu'.trans ?_
    unfold price
    linarith [mul_nonneg (sq_nonneg (y-x))
      (mul_nonneg hp.le (add_nonneg (shell_nonneg P.κ x) (shell_nonneg P.κ y)))]
  have h₁ : 0 < |x| := by linarith [abs_sub_abs_le_abs_sub y x]
  have hr : P.rate x = P.rate y := by
    unfold rate
    split_ifs with hu hv hv
    · rfl
    · rw [abs_of_nonneg (le_of_not_gt hv)] at h₀
      linarith [le_abs_self (y-x)]
    · rw [abs_of_neg hv] at h₀
      linarith [neg_le_abs (y-x)]
    · rfl
  rw [show P.outer h y - P.outer h x = wing x*(P.root h y-P.root h x) +
      (wing y-wing x)*P.root h y by unfold outer; ring]
  exact P.price_bound (P.weighted h h₁ hy hr) (P.clip_gap h hd)

theorem outer_diff (h : ℝ) {x y : ℝ} (hd : |y-x| ≤ 1) :
    (P.outer h y - P.outer h x)^2 ≤
      (y-x)^2 * P.price * (shell P.κ x + shell P.κ y) := by
  rcases le_total |x| |y| with hxy|hxy
  · exact P.ordered h hd hxy
  rw [sub_sq_comm,sub_sq_comm y x,add_comm]
  exact P.ordered h (by rwa [abs_sub_comm]) hxy

assert_kernel_only outer_diff
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
