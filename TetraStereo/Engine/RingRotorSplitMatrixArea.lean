import TetraStereo.Engine.RingRotorSplitMatrixRank

/-! # Exact energy and area identities for arbitrary planar axis schedules -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

abbrev Plane := E (Fin 2)

def wedge (x y : Plane) := x 0 * y 1 - x 1 * y 0

theorem lagrange (x y : Plane) :
    (wedge x y)^2 + ⟪x,y⟫_ℝ ^ 2 = ‖x‖^2 * ‖y‖^2 := by
  simp only [wedge,EuclideanSpace.norm_sq_eq,PiLp.inner_apply,Fin.sum_univ_two,
    RCLike.inner_apply',conj_trivial,Real.norm_eq_abs,sq_abs]
  ring

variable {S : Model (Fin 2)} {ρ α σ : ℝ} {axis : ℕ → Plane}

def squeeze (ρ : ℝ) (e x : Plane) := ρ • x + ((1-ρ)*⟪e,x⟫_ℝ) • e

/-- The unit eigenvector schedule is indexed from the first ratio after launch. -/
structure Planar (S : Model (Fin 2)) (ρ α σ : ℝ) (axis : ℕ → Plane) : Prop where
  positive : 0 < ρ
  contract : ρ < 1
  friction : 0 < α
  amplitude : 0 < σ
  unit : ∀ n, ‖axis n‖ = 1
  split : ∀ n x, S.R (n+1) x = squeeze ρ (axis n) x
  damping : ∀ n x, S.D (n+1) x = α • x
  bath : ∀ n x, S.noise (n+1) x = σ • x

lemma squeeze_wedge (e x y : Plane) (he : ‖e‖ = 1) :
    wedge (squeeze ρ e x) (squeeze ρ e y) = ρ * wedge x y := by
  have h : ‖e‖^2 = 1 := by simp [he]
  simp only [wedge,squeeze,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply',conj_trivial,
    Real.norm_eq_abs,sq_abs] at h ⊢
  linear_combination ρ*(1-ρ)*(x 0*y 1-x 1*y 0)*h

lemma squeeze_norm (e x : Plane) (he : ‖e‖ = 1) :
    ‖squeeze ρ e x‖^2 = ρ^2 * ‖x‖^2 + (1-ρ^2) * ⟪e,x⟫_ℝ^2 := by
  rw [squeeze,norm_add_sq_real]
  simp only [real_inner_smul_left,real_inner_smul_right,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,he,real_inner_comm x e]
  ring

namespace Planar
variable (H : S.Planar ρ α σ axis)
include H

theorem area (n : ℕ) (x y : Plane) :
    wedge (S.P n x) (S.P n y) = ρ^n * wedge x y := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [P,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      H.split,H.split,squeeze_wedge _ _ _ (H.unit n),ih,pow_succ]
    ring

theorem limits (n : ℕ) (x : Plane) :
    ρ * ‖x‖ ≤ ‖S.R (n+1) x‖ ∧ ‖S.R (n+1) x‖ ≤ ‖x‖ := by
  have h := lagrange (axis n) x
  rw [H.unit,one_pow,one_mul] at h
  have hρ := H.positive
  have hs := squeeze_norm (ρ := ρ) (axis n) x (H.unit n)
  rw [H.split]
  have hp : 0 ≤ 1-ρ^2 := by nlinarith [H.contract]
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,hs]
    exact le_add_of_nonneg_right (mul_nonneg hp (sq_nonneg _))
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hs]
    nlinarith [mul_nonneg hp (sq_nonneg (wedge (axis n) x)),
      congrArg ((1-ρ^2) * ·) h]

theorem nonexpansive (n : ℕ) (x : Plane) : ‖S.P n x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp [P]
  | succ n ih => exact (H.limits n _).2.trans ih

theorem nonzero (n : ℕ) {x : Plane} (hx : x ≠ 0) : 0 < ‖S.P n x‖ := by
  induction n with
  | zero => simpa only [P,ContinuousLinearMap.id_apply] using norm_pos_iff.mpr hx
  | succ n ih => exact (mul_pos H.positive ih).trans_le (H.limits n _).1

theorem thermostat (n : ℕ) (x : Plane) :
    σ • S.T (n+1) x = α • S.P n x + S.P (n+1) x := by
  rw [← H.bath n,T,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply,H.damping,Nat.add_sub_cancel]
  rfl

theorem exposure_bound (n : ℕ) (x : Plane) :
    ‖S.T (n+1) x‖ ≤ ((1+α)/σ) * ‖S.P n x‖ := by
  have ht := norm_add_le (α • S.P n x) (S.P (n+1) x)
  rw [← H.thermostat,norm_smul,norm_smul,Real.norm_of_nonneg H.amplitude.le,
    Real.norm_of_nonneg H.friction.le] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ H.amplitude]
  have h : ‖S.P (n+1) x‖ ≤ ‖S.P n x‖ := (H.limits n _).2
  linarith

theorem exposure_energy (n : ℕ) (x : Plane) :
    σ^2 * ‖S.T (n+1) x‖^2 * (1+ρ) =
      (α^2 * (1+ρ)+2*α*ρ) * ‖S.P n x‖^2 +
      (1+ρ+2*α) * ‖S.P (n+1) x‖^2 := by
  have he := congrArg (fun z => ‖z‖ ^ 2) (H.thermostat n x)
  simp only [norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    real_inner_smul_left] at he
  rw [he]
  have hr : S.P (n+1) x = squeeze ρ (axis n) (S.P n x) := H.split _ _
  rw [hr,squeeze_norm _ _ (H.unit n)]
  simp only [squeeze,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (S.P n x) (axis n)]
  ring

assert_kernel_only exposure_energy
assert_kernel_only area
assert_kernel_only exposure_bound
end Planar
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
