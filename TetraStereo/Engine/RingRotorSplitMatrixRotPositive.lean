import TetraStereo.Engine.RingRotorSplitMatrixRotBoundary

/-! # Uniform coercivity before the last rotating contraction -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}
    {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L) {μ : Measure (Bath (Fin 2))} {p b : ℝ}

namespace Panel
variable (D : Panel)

variable {h : ℝ}
    (hh : 0 < h)
    (h₀ : ∀ v, S.R 0 v = v)
    (hB : ∀ n v, (S.B n).symm v = h⁻¹ • (v + S.R n v))


include H

theorem rayleigh (n : ℕ) (x : Plane) :
    ρ * ‖x‖^2 ≤ ⟪x,S.R (n+1) x⟫_ℝ ∧ ‖S.R (n+1) x‖^2 ≤ ⟪x,S.R (n+1) x⟫_ℝ := by
  have he := lagrange (axis n) x
  rw [H.unit,one_pow,one_mul] at he
  have hr := H.positive
  have hp := sub_pos.mpr H.contract
  rw [H.split,squeeze_norm _ _ (H.unit n)]
  simp only [squeeze,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (axis n) x]
  constructor
  · nlinarith [mul_nonneg hp.le (sq_nonneg ⟪axis n,x⟫_ℝ)]
  · nlinarith [mul_nonneg (mul_pos hr hp).le
      (show 0 ≤ ‖x‖^2-⟪axis n,x⟫_ℝ^2 by nlinarith)]

def back (H : S.Planar ρ α σ axis) (n : ℕ) := (S.P n).comp (H.inverse (n+1))

lemma back_cancel (n : ℕ) (v : Plane) : S.R (n+1) (back H n v) = v := by
  have hx := H.cancel_right (n+1) v
  rw [P] at hx
  exact hx

lemma back_positive (n : ℕ) (v : Plane) :
    ‖v‖^2 ≤ ⟪v,back H n v⟫_ℝ ∧ ρ * ‖back H n v‖ ≤ ‖v‖ := by
  have h₁ := (rayleigh (H:=H) n (back H n v)).2
  have h₂ := (H.limits n (back H n v)).1
  rw [back_cancel,real_inner_comm] at h₁
  rw [back_cancel] at h₂
  exact ⟨h₁,h₂⟩

include h₀ in
lemma all_frames (n : ℕ) (x : Plane) :
    ρ * ‖x‖^2 ≤ ⟪x,S.R n x⟫_ℝ ∧ ‖S.R n x‖ ≤ ‖x‖ := by
  cases n with
  | zero =>
    rw [h₀,real_inner_self_eq_norm_sq]
    exact ⟨mul_le_of_le_one_left (sq_nonneg _) H.contract.le,le_rfl⟩
  | succ n => exact ⟨(rayleigh (H:=H) n x).1,(H.limits n x).2⟩

def stiff (H : S.Planar ρ α σ axis) (n : ℕ) : Plane →L[ℝ] Plane :=
  back H n + ContinuousLinearMap.id ℝ Plane + ContinuousLinearMap.id ℝ Plane + S.R n

include h₀ in
theorem stiff_bounds (n : ℕ) (v : Plane) :
    (3+ρ) * ‖v‖ ≤ ‖stiff H n v‖ ∧ ‖stiff H n v‖ ≤ (ρ⁻¹+3)*‖v‖ := by
  obtain ⟨h₁,h₂⟩ := back_positive (H:=H) n v
  obtain ⟨h₃,h₄⟩ := all_frames (H:=H) h₀ n v
  have hρ := H.positive
  constructor
  · by_cases hv : v = 0
    · simp [hv]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
    have he := (le_abs_self _).trans (abs_real_inner_le_norm v (stiff H n v))
    simp only [stiff,ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,
      inner_add_right,real_inner_self_eq_norm_sq] at he
    simp only [stiff,ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply]
    nlinarith
  · have hv : ‖back H n v‖ ≤ ρ⁻¹ * ‖v‖ := (le_inv_mul_iff₀ hρ).mpr h₂
    simp only [stiff,ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply]
    linarith [norm_add_le (back H n v) v,norm_add_le (back H n v + v) v,
      norm_add_le (back H n v + v + v) (S.R n v)]

assert_kernel_only back_positive
assert_kernel_only stiff_bounds
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
