import TetraStereo.Engine.RingRotorSplitMatrixArea

/-! # Area controls both direction drift and transverse error -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

variable (S : Model (Fin 2))

def slope (a : Plane) (n : ℕ) (x : Plane) :=
  ⟪S.P n a,S.P n x⟫_ℝ / ‖S.P n a‖^2

def residual (a : Plane) (n : ℕ) (x : Plane) :=
  S.P n x - S.slope a n x • S.P n a

def decay (ρ : ℝ) (a : Plane) (n : ℕ) := ρ^n / ‖S.P n a‖^2

namespace Planar
variable {S} (H : S.Planar ρ α σ axis) (ha : a ≠ 0)
include H ha

theorem parallel (n : ℕ) : S.slope a n a = 1 := by
  rw [slope,real_inner_self_eq_norm_sq,div_self (pow_ne_zero _ (H.nonzero n ha).ne')]

theorem orthogonal (n : ℕ) (x : Plane) : ⟪S.P n a,S.residual a n x⟫_ℝ = 0 := by
  rw [residual,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    slope,div_mul_cancel₀ _ (pow_ne_zero _ (H.nonzero n ha).ne'),sub_self]

theorem height (n : ℕ) (x : Plane) :
    ‖S.P n a‖ * ‖S.residual a n x‖ = ρ^n * |wedge a x| := by
  have hw : wedge (S.P n a) (S.residual a n x) = wedge (S.P n a) (S.P n x) := by
    simp only [wedge,residual,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have he := lagrange (S.P n a) (S.residual a n x)
  rw [hw,H.area,H.orthogonal ha,zero_pow (by decide : 2 ≠ 0),add_zero,← mul_pow] at he
  have hr := congrArg Real.sqrt he.symm
  rw [Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)),Real.sqrt_sq_eq_abs,
    abs_mul,abs_of_nonneg (pow_nonneg H.positive.le _)] at hr
  exact hr

theorem residual_bound (n : ℕ) (x : Plane) :
    ‖S.residual a n x‖ ≤ S.decay ρ a n * (‖a‖ * |wedge a x|) := by
  have hp := H.nonzero n ha
  rw [decay,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hp 2)]
  calc
    _ = ‖S.P n a‖ * (‖S.P n a‖ * ‖S.residual a n x‖) := by ring
    _ = ρ^n * (‖S.P n a‖ * |wedge a x|) := by rw [H.height ha]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (H.nonexpansive _ _) (abs_nonneg _)) (pow_nonneg H.positive.le _)

theorem slope_step (n : ℕ) (x : Plane) :
    dist (S.slope a n x) (S.slope a (n+1) x) ≤
      S.decay ρ a (n+1) * (|wedge a x| / ρ) := by
  have hp := H.nonzero (n+1) ha
  have he :
      (S.slope a (n+1) x - S.slope a n x) * ‖S.P (n+1) a‖^2 =
      ⟪S.P (n+1) a,S.R (n+1) (S.residual a n x)⟫_ℝ := by
    rw [sub_mul,slope,div_mul_cancel₀ _ (pow_ne_zero _ hp.ne'),residual,
      map_sub,map_smul,inner_sub_right,real_inner_smul_right]
    change _ = ⟪S.P (n+1) a,S.P (n+1) x⟫_ℝ -
      S.slope a n x * ⟪S.P (n+1) a,S.P (n+1) a⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
  rw [dist_comm,Real.dist_eq,decay,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hp 2),
    ← abs_of_pos (pow_pos hp 2),← abs_mul,he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hn : ‖S.P (n+1) a‖ ≤ ‖S.P n a‖ := (H.limits n _).2
  refine (mul_le_mul hn (H.limits n _).2 (norm_nonneg _) (norm_nonneg _)).trans ?_
  rw [H.height ha,pow_succ,mul_assoc,mul_div_cancel₀ _ H.positive.ne']

assert_kernel_only residual_bound
assert_kernel_only slope_step
end Planar
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
