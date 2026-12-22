import TetraStereo.Engine.RingRotorSplitMatrixDebris

/-! # The exact deterministic reduction of noisy position reports to a scalar signal -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

namespace Joint
variable {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L)
include J


variable {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ n v, ‖(S.B (n+1)).symm v‖ ≤ C*‖v‖)
    (hF : ∀ n v w, ‖S.cell n v - S.cell n w‖ ≤ C*‖v-w‖)
    {p c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c))
    (x : Phase (Fin 2)) (w : Bath (Fin 2)) (r : Record (Fin 2))
include hC hB hF hc ht

/-- No independence or distribution assumptions enter the reduction. Reports may
depend on the entire noise stream. Observation index n reads physical kick n+1. -/
theorem reported {m : ℕ → ℝ}
    (hw : Summable (fun j : ℕ => m j * ((j+1:ℕ):ℝ)^(p/2)))
    (hr : ∀ j, ‖r j - S.positions x w j‖ ≤ m j) :
    let V := fun j => S.cell j (S.positions x w j) - S.cell j (r j)
    Summable (fun j => H.inverseRow L (j+1) (V j)) ∧
      Tendsto (fun n =>
        (S.read S.reference r (S.pivot a n,n+1) - w (S.pivot a n,n+1)) / signal S a n)
      atTop (𝓝 (L (S.u x) + ∑' j, H.inverseRow L (j+1) (V j))) := by
  intro V
  have hm : Summable (fun j => ‖r j - S.positions x w j‖ / ‖S.P (j+1) a‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun j => div_le_div_of_nonneg_right (hr j) (norm_nonneg _)) ((J.mesh_iff hc ht m).mpr hw)
  have hv := cell_summable hF hm
  refine ⟨J.summable hv,?_⟩
  have h := (J.local_summable hC hB hF hm).tendsto_atTop_zero.add (J.correction hv (S.u x))
  rw [zero_add] at h
  apply h.congr
  intro n
  rw [H.report_delta,add_div,S.readRow_eval,signal,mul_div_mul_left _
    _ (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))]
  rfl

assert_kernel_only reported
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
