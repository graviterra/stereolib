import TetraStereo.Engine.RingRotorSplitMatrixSigned

/-! # The deterministic D.1 assertions for the physical split and a common launch functional -/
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


variable {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hB : ∀ n v, (S.B (n+1)).symm v = h⁻¹ • (v + S.R (n+1) v))
    (hF : ∀ n v w, ‖S.cell n v - S.cell n w‖ ≤ C*‖v-w‖)
    {p c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c))
    {m : ℕ → ℝ} (hm : ∀ j, 0 ≤ m j)
include hh hC hB hF hc ht hm

theorem physical :
    (Summable (fun j => signal S a j ^ 2) ↔ 1 < p) ∧
    (Summable (fun j => m j * ‖H.inverseRow L (j+1)‖) ↔
      Summable (fun j : ℕ => m j * ((j+1:ℕ):ℝ)^(p/2))) ∧
    (Summable (fun j : ℕ => m j * ((j+1:ℕ):ℝ)^(p/2)) →
      ∀ (x : Phase (Fin 2)) (w : Bath (Fin 2)) (r : Record (Fin 2)),
        (∀ j, ‖r j - S.positions x w j‖ ≤ m j) →
        let V := fun j => S.cell j (S.positions x w j) - S.cell j (r j)
        Summable (fun j => H.inverseRow L (j+1) (V j)) ∧
        Tendsto (fun n =>
          (S.read S.reference r (S.pivot a n,n+1) - w (S.pivot a n,n+1)) / signal S a n)
          atTop (𝓝 (L (S.u x) + ∑' j, H.inverseRow L (j+1) (V j)))) := by
  refine ⟨J.signal_phase hc ht,(J.strength_iff m hm).trans (J.mesh_iff hc ht m),
    fun hw x w r hr => J.reported (show 0 ≤ C + 2/h by positivity) ?_ ?_ hc ht x w r hw hr⟩
  · intro n v
    rw [hB,norm_smul,Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add le_rfl (H.limits n v).2)) (inv_nonneg.mpr hh.le)).trans ?_
    linarith [mul_nonneg hC (norm_nonneg v),show 2/h * ‖v‖ = 2 * (h⁻¹*‖v‖) by ring]
  · intro n v z
    exact (hF n v z).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (norm_nonneg _))

assert_kernel_only physical
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
