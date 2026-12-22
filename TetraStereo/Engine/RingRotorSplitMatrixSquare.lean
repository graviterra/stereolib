import TetraStereo.Engine.RingRotorSplitMatrixRadial

/-! # Square-root estimates for the two sides at any scale -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp

variable (P : Cusp)


def root (h x : ℝ) := √(P.shape h x)
def mass := P.coefficient (-1) + P.coefficient 1
def order := (P.κ-1)/2

lemma mass_pos : 0 < P.mass :=
  add_pos (P.coefficient_pos _) (P.coefficient_pos _)

lemma order_le : P.order ≤ 1 := by
  unfold order
  linarith [P.large]

lemma sq_root (h x : ℝ) : (P.root h x)^2 = P.shape h x :=
  sq_sqrt (P.shape_nonneg _ _)

lemma root_eq (h x : ℝ) : P.root h x =
    √(P.coefficient x) * radial P.order (P.rate x * h^2/2) |x| := by
  have hx := P.coefficient_pos x
  refine (sq_eq_sq₀ (sqrt_nonneg _) (by unfold radial; positivity)).mp ?_
  rw [sq_sqrt (P.shape_nonneg _ _), mul_pow, sq_sqrt hx.le, radial, mul_pow, ← rpow_mul_natCast (abs_nonneg x),
    Nat.cast_ofNat,order,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), sq (exp _), ← exp_add, sq_abs,
    shape,decay,tangent]
  ring_nf

lemma root_small {x : ℝ} (h : ℝ) (hx : |x| ≤ 2) :
    (P.root h x)^2 ≤ 5 * P.mass * shell P.κ x := by
  rw [P.sq_root]
  refine (P.upper h x).trans ?_
  change P.mass * |x|^(P.κ-1) ≤ _
  rw [shell, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hp := P.mass_pos
  have hh : 1 + x^2 ≤ 5 := by nlinarith [sq_abs x,abs_nonneg x]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ P.mass * |x|^(P.κ-1))).trans_eq
    (by ring)

lemma root_tail (h : ℝ) {x y : ℝ} (hx : 0 < |x|) (hy : |x| ≤ |y|)
    (hr : P.rate x = P.rate y) :
    |P.root h y - P.root h x| ≤
       √(P.coefficient x) * (|y-x| * (|x|^(P.order-1) * (|P.order|+2))) := by
  have he : P.coefficient y = P.coefficient x := by rw [coefficient, coefficient, hr]
  rw [P.root_eq,P.root_eq,he,← hr,← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((radial_bound hx hy P.order_le ?_).trans ?_) (sqrt_nonneg _)
  · have hx' := P.rate_pos x
    positivity
  · exact mul_le_mul_of_nonneg_right (abs_sub_abs_le_abs_sub y x) (by positivity)

assert_kernel_only root_eq
assert_kernel_only root_tail
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
