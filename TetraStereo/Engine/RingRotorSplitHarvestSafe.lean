import TetraStereo.Engine.RingRotorSplitHarvestAccumulate

/-! # Infinite safe width for Gaussian and arbitrarily smoothed cusp innovations -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
open GaussianBound
open Split.Storage (unpack refresh refresh_meas nearest nearest_meas white_row)
open Split.Storage.Device (resample putRow put_meas earned waiting wait_eq waiting_meas spending
  close_grid mass cube cube_spending)

variable {μ : Measure (Bath (Fin 2))} [IsProbabilityMeasure μ]

variable (D : Panel) {S : Model (Fin 2)} {ρ α σ h W p : ℝ} {axis : ℕ → Plane}
open Classical
variable (H : S.Planar ρ α σ axis) (hh : 0 < h)
  (hB : ∀ n v, (S.B (n+1)).symm v = h⁻¹ • (v + S.R (n+1) v))
  (hW : ∀ n, D.radius n ≤ W)
include H hh hB hW

theorem white_safe (hd : ¬ Summable (D.width p)) (x : Phase (Fin 2)) :
    ∀ᵐ w ∂bath (white (Fin 2 × ℕ)), ¬ Summable (fun n =>
      if D.safe (fun j => (S.positions x w.1 j).ofLp) w.2 n then D.width p n else 0) :=
  D.refill_safe H hh hB hW white_refill hd x

theorem cusp_safe (P : Robust.Cusp) {s : ℕ → ℝ}
    (hi : iIndepFun (fun j (w : Bath (Fin 2)) => w j) μ)
    (hm : ∀ j : Fin 2 × ℕ, μ.map (fun w => w j) = P.noise (s j.2))
    (hd : ¬ Summable (D.width p)) (x : Phase (Fin 2)) :
    ∀ᵐ w ∂bath μ, ¬ Summable (fun n =>
      if D.safe (fun j => (S.positions x w.1 j).ofLp) w.2 n then D.width p n else 0) :=
  D.refill_safe H hh hB hW (cusp_refill P hi hm) hd x

assert_kernel_only white_safe
assert_kernel_only cusp_safe
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
