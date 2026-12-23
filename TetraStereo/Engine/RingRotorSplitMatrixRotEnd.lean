import TetraStereo.Engine.RingRotorSplitMatrixRotExchange
import TetraStereo.Engine.RingRotorSplitHarvestTotals

/-! # Complete actual rotating report phase laws, including the critical powers -/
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

open GaussianBound
open Split.Storage (Class white_volume)
open Split.Storage.Device (putRow put_meas)


variable {C h M c : ℝ} (F : Regular S C) (hh : 0 < h)
    (hB : ∀ n v, (S.B (n+1)).symm v = h⁻¹ • (v + S.R (n+1) v))
    (hM : ∀ n, D.radius n ≤ M)
    (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c))
include J F hh hB hM hc ht

theorem white_report :
    Gate W H L p 1 ∧ D.Classification S W H L p 1 := by
  have hg := J.white_gate hh F.pos.le hB F.upper hc ht
  exact ⟨hg,projected J D F gaussian_admits hg hc ht (D.white_safe H hh hB hM)⟩

theorem cusp_report (P : Robust.Cusp) {s : ℕ → ℝ}
    (hs : ∀ n, 0 ≤ s n) (hS : ∀ n, s n ≤ 1)
    (hj : P.κ = 1 → P.left ≠ P.right)
    [IsProbabilityMeasure μ]
    (hi : iIndepFun (fun j (w : Bath (Fin 2)) => w j) μ)
    (hm : ∀ j : Fin 2 × ℕ, μ.map (fun w => w j) = P.noise (s j.2))
    (hb : (∃ q, Power.Size s q ∧ b = min (2/P.κ) (1+(2-P.κ)*q)) ∨
      ((∀ n, s n = 0) ∧ b = 2/P.κ)) :
    Gate μ H L p b ∧ D.Classification S μ H L p b := by
  have hg := J.cusp_gate hh F.pos.le hB F.upper hc ht P hs hS hj hi hm hb
  exact ⟨hg,projected J D F (cusp_admits P hs hi hm) hg hc ht (D.cusp_safe H hh hB hM P hi hm)⟩

assert_kernel_only white_report
assert_kernel_only cusp_report
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
