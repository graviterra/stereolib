import TetraStereo.Engine.RingRotorSplitMatrixSquare

/-! # A unit cutoff converts the singular derivative to an integrable shell -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp

variable (P : Cusp)


def wing (x : ℝ) := min |x| 1
def outer (h x : ℝ) := wing x * P.root h x
def inner (h x : ℝ) := P.shape h x - P.outer h x ^ 2
def factor := 2 * P.mass * (|P.order|+2)^2

lemma wing_bounds (x : ℝ) : wing x ∈ Icc 0 1 :=
  ⟨le_min (abs_nonneg _) zero_le_one,min_le_right _ _⟩

lemma wing_sq (x : ℝ) : wing x^2 ≤ x^2 := by
  rw [← sq_abs x]
  exact pow_le_pow_left₀ (wing_bounds x).1 (min_le_left _ _) _

lemma wing_weight {x κ : ℝ} (hx : 0 < |x|) :
    wing x ^ 2 * |x|^(κ-1-2) ≤ 2 * shell κ x := by
  rw [rpow_sub hx (κ-1) 2,rpow_two,sq_abs,shell,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (by nlinarith [sq_abs x] : 0 < x^2) (by positivity)]
  have hh : wing x^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (wing_bounds x).1 (wing_bounds x).2 2
  have he : wing x^2 * (1+x^2) ≤ 2*x^2 := by
    nlinarith [wing_sq x,mul_le_mul_of_nonneg_right hh (sq_nonneg x)]
  convert mul_le_mul_of_nonneg_right he (rpow_nonneg (abs_nonneg x) (κ-1)) using 1 <;> ring

lemma factor_pos : 0 < P.factor := by
  have := P.mass_pos
  unfold factor
  positivity

theorem weighted (h : ℝ) {x y : ℝ} (hx : 0 < |x|) (hy : |x| ≤ |y|)
    (hr : P.rate x = P.rate y) :
    (wing x * (P.root h y - P.root h x))^2 ≤
      (y-x)^2 * P.factor * shell P.κ x := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (P.root_tail h hx hy hr) 2
  rw [sq_abs,mul_pow,sq_sqrt (P.coefficient_pos _).le,mul_pow,sq_abs,mul_pow,
    ← rpow_mul_natCast hx.le,Nat.cast_ofNat,show (P.order-1)*2 = P.κ-1-2 by unfold order; ring] at hh
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
  have hp := P.mass_pos
  have hl := mul_le_mul (show P.coefficient x ≤ P.mass from P.cap x)
    (wing_weight (κ := P.κ) hx) (by positivity) hp.le
  unfold factor
  convert mul_le_mul_of_nonneg_right hl (show 0 ≤ (y-x)^2 * (|P.order|+2)^2 by positivity) using 1 <;> ring

lemma inner_bound (h x : ℝ) :
    0 ≤ P.inner h x ∧ P.inner h x ≤ 5 * P.mass * shell P.κ x := by
  rw [inner,← P.sq_root,outer,mul_pow]
  constructor
  · exact sub_nonneg.mpr (mul_le_of_le_one_left (sq_nonneg _)
      (by simpa using pow_le_pow_left₀ (wing_bounds x).1 (wing_bounds x).2 2))
  rcases le_or_gt |x| 2 with hx|hx
  · exact (sub_le_self _ (by positivity)).trans (P.root_small h hx)
  rw [wing,min_eq_right (by linarith : 1 ≤ |x|),one_pow,one_mul,sub_self]
  have := P.mass_pos
  have := shell_nonneg P.κ x
  positivity

assert_kernel_only weighted
assert_kernel_only inner_bound
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
