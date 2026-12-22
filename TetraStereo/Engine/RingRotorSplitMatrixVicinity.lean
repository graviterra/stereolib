import TetraStereo.Engine.RingRotorSplitMatrixDisplace

/-! # Uniform local kick control from bounds on the drift inverses and cell maps -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}


namespace Planar
variable {S : Model (Fin 2)} (H : S.Planar ρ α σ axis)
    {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ n v, ‖(S.B (n+1)).symm v‖ ≤ C*‖v‖)
    (hF : ∀ n v w, ‖S.cell n v - S.cell n w‖ ≤ C*‖v-w‖)
include H

include hB hF in
theorem current_bound (n : ℕ) (v w : Plane) :
    ‖S.current n v - S.current n w‖ ≤ (2*C/ρ)*‖v-w‖ := by
  have he : S.R (n+1) (S.current n v - S.current n w) =
      S.cell n v - S.cell n w - (S.B (n+1)).symm (v-w) := by
    rw [cell,cell,map_sub,map_sub]
    abel
  rw [div_mul_eq_mul_div,le_div_iff₀ H.positive,mul_comm]
  refine (H.limits n _).1.trans ?_
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (hF n v w) (hB n (v-w))).trans_eq ?_)
  ring

theorem nearby_eq (n : ℕ) (v z : Plane) :
    σ • S.nearby n v z = (S.B (n+1)).symm z - S.cell n v - α • S.current n v := by
  rw [← H.bath,nearby,ContinuousLinearEquiv.apply_symm_apply,map_sub,cell,
    ContinuousLinearMap.add_apply,H.damping]
  abel

include hC hB hF in
theorem nearby_bound (n : ℕ) (v w z y : Plane) :
    ‖S.nearby n v z - S.nearby n w y‖ ≤
      ((C + α*(2*C/ρ))/σ)*(‖v-w‖+‖z-y‖) := by
  have he : σ • (S.nearby n v z - S.nearby n w y) =
      (S.B (n+1)).symm (z-y) - (S.cell n v - S.cell n w) -
        α • (S.current n v - S.current n w) := by
    rw [smul_sub,H.nearby_eq,H.nearby_eq,map_sub,smul_sub]
    abel
  rw [div_mul_eq_mul_div,le_div_iff₀ H.amplitude,mul_comm,← Real.norm_of_nonneg H.amplitude.le,
    ← norm_smul,he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg H.friction.le]
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add (hB n (z-y)) (hF n v w)))
    (mul_le_mul_of_nonneg_left (H.current_bound hB hF n v w) H.friction.le)).trans ?_
  have hα := H.friction
  have hρ := H.positive
  linarith [show 0 ≤ α * (2*C/ρ) * ‖z-y‖ by positivity]

assert_kernel_only nearby_bound
end Planar
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
