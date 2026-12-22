import TetraStereo.Engine.RingRotorSplitMatrixStrength

/-! # Joint corrected launch recovery with independent two-sided cusp kicks -/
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


open MeasureTheory ProbabilityTheory GaussianBound
variable {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hB : ∀ n v, (S.B (n+1)).symm v = h⁻¹ • (v + S.R (n+1) v))
    (hF : ∀ n v z, ‖S.cell n v - S.cell n z‖ ≤ C*‖v-z‖)
    {p c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c))
include hh hC hB hF hc ht


theorem cusp (P : Robust.Cusp) {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) (hS : ∀ n, s n ≤ 1)
    (hj : P.κ = 1 → P.left ≠ P.right)
    (hp : (∃ q, Power.Size s q ∧ p ≤ min (2/P.κ) (1+(2-P.κ)*q)) ∨
      ((∀ n, s n = 0) ∧ p ≤ 2/P.κ))
    {μ : Measure (Bath (Fin 2))} [IsProbabilityMeasure μ]
    (hi : iIndepFun (fun j (w : Bath (Fin 2)) => w j) μ)
    (hm : ∀ j : Fin 2 × ℕ, μ.map (fun w => w j) = P.noise (s j.2)) :
    Corrected μ H L p := by
  apply J.corrected hh hC hB hF hc ht
  exact P.recovered (s := fun n => s (n+1)) hj (fun n => measurable_pi_apply (index S a n))
    (hi.precomp (g := index S a) (index_injective S a)) (fun n => hm (index S a n))
    (J.cusp_phase hc ht P hs hp) (fun n => hs (n+1)) (fun n => hS (n+1))

assert_kernel_only cusp
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
