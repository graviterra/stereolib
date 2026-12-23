import TetraStereo.Engine.RingRotorSplitMatrixRotRich

/-! # Diverging safe widths make the projected report laws equivalent -/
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

open Split.Storage.Device (Admissible adjust_rows draws)
open Split.Storage (bilip unpack)
variable {C : ℝ} (F : Regular S C)


variable {κ : ℝ} {s : ℕ → ℝ} [IsProbabilityMeasure μ]
    (hμ : Admits μ κ s) (G : Gate μ H L p b)
    {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c))
include J F hμ G hc ht

theorem unlimited (x y : Phase (Fin 2)) (hx : D.Rich S μ p x) :
    D.law S μ x ≪ D.law S μ y := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hh => ?_
  have hp : ∀ᵐ r ∂D.law S μ y, r ∈ Aᶜ := by simpa [ae_iff] using hh
  let B := 2*C*|L (S.u y)-L (S.u x)|
  let T := {I : Finset ℕ // B < ∑ j ∈ I, D.stock S a j ∧ ∀ j ∈ I, 0 < D.radius j}
  have he : ∀ᵐ w ∂bath μ, ∀ I : T, D.onClear I.val Aᶜ (S.positions x w.1) w.2 :=
    ae_all_iff.mpr fun I => pass J D F hμ G x y I.property.1 I.property.2 hA.compl hp
  have hy : ∀ᵐ w ∂bath μ, D.output S x w ∈ Aᶜ := by
    filter_upwards [he,collect J D hc ht x hx B] with w hw hw'
    obtain ⟨I,hI,hi⟩ := hw'
    exact hw ⟨I,hI,fun j hj => (hi j hj).1⟩ (fun j hj => (hi j hj).2)
  rw [law,Measure.map_apply (D.output_meas x) hA]
  simpa [ae_iff] using hy

assert_kernel_only unlimited
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
