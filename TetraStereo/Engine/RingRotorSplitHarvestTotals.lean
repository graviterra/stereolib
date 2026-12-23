import TetraStereo.Engine.RingRotorSplitHarvestCompare

/-! # Two-sided bounds on the full extended radius, including infinite series -/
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

variable {S : Model (Fin 2)} {ρ α σ h W p : ℝ} {axis : ℕ → Plane}

variable {a : Plane} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
  (J : Joint H a L) {C c : ℝ} (F : Regular S C)
  (hc : 0 < c)
  (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c))
include J F hc ht


def extendedWidth (D : Panel) (p : ℝ) :=
  ∑' n, ENNReal.ofReal (2 * D.width p n)

def extendedRadius (D : Panel) (H : S.Planar ρ α σ axis) (L : Plane →L[ℝ] ℝ) :=
  ∑' n, ENNReal.ofReal (D.osc H L n)

theorem total_comparable :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ D : Panel,
      ENNReal.ofReal l * D.extendedWidth p ≤ D.extendedRadius H L ∧
      D.extendedRadius H L ≤ ENNReal.ofReal u * D.extendedWidth p := by
  obtain ⟨l,u,hl,hu,h⟩ := comparable J F hc ht
  refine ⟨l/2,u/2,by positivity,by positivity,fun D => ?_⟩
  unfold extendedWidth extendedRadius
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  constructor
  · refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ l/2)]
    exact ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by ring)) (h D n).1)
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ u/2)]
  exact ENNReal.ofReal_le_ofReal ((h D n).2.trans_eq (by ring))

assert_kernel_only total_comparable
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
