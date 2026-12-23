import TetraStereo.Engine.RingRotorSplitMatrixRotInterval

/-! # Full finite-width trichotomy for the actual projected laws -/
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


variable {C : ℝ} (F : Regular S C) {κ : ℝ} {s : ℕ → ℝ}
    [IsProbabilityMeasure μ] (hμ : Admits μ κ s) (G : Gate μ H L p b)
    {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c))
include J F hμ G hc ht

theorem finite_width (hw : Summable (D.width p)) (x y : Phase (Fin 2)) :
    (D.law S μ x ≪ D.law S μ y ↔ L (S.u x) = L (S.u y) ∨ b < p) ∧
    (D.law S μ x ⟂ₘ D.law S μ y ↔
      L (S.u x) ≠ L (S.u y) ∧ p ≤ b ∧ D.radiusStar H L ≤ |L (S.u x) - L (S.u y)|) := by
  have hs := (osc_iff J D F hc ht).mpr hw
  have ha := D.dominates_iff F hμ G hs hw x y
  refine ⟨ha,fun hm => ?_,fun ⟨hne,hp,hd⟩ =>
    outside J D F (G.correct hp) hs hw x y (D.actual hμ x) (D.actual hμ y) hne hd⟩
  haveI : IsProbabilityMeasure (bath μ) := by unfold bath; infer_instance
  haveI : IsProbabilityMeasure (D.law S μ x) :=
    Measure.isProbabilityMeasure_map (D.output_meas x).aemeasurable
  have hn : ¬ (L (S.u x) = L (S.u y) ∨ b < p) := fun he =>
    (NeZero.ne _) (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular (ha.mpr he) hm)
  obtain ⟨hne,hp⟩ := (not_or.mp hn)
  refine ⟨hne,le_of_not_gt hp,le_of_not_gt fun he => ?_⟩
  rw [abs_sub_comm] at he
  obtain ⟨m,hm'⟩ := D.reach F hs he
  exact D.contact F hμ G x y hm' hm

assert_kernel_only finite_width
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
