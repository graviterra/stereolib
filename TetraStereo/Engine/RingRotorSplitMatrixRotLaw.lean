import TetraStereo.Engine.RingRotorSplitMatrixRotUnlimited

/-! # Both branches of the projected law classification for mixed measurements -/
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


def Classification (D : Panel) (S : Model (Fin 2)) (μ : Measure Noise)
    (H : S.Planar ρ α σ axis) (L : Plane →L[ℝ] ℝ) (p b : ℝ) :=
  (Exact μ S L ↔ p ≤ b) ∧
  (Summable (D.osc H L) ↔ Summable (D.width p)) ∧
  ∀ x y : Phase (Fin 2),
    (D.law S μ x ≪ D.law S μ y ↔
      L (S.u x) = L (S.u y) ∨ b < p ∨ ¬ Summable (D.width p)) ∧
    (D.law S μ x ⟂ₘ D.law S μ y ↔
      L (S.u x) ≠ L (S.u y) ∧ p ≤ b ∧ Summable (D.width p) ∧
      D.radiusStar H L ≤ |L (S.u x)-L (S.u y)|)

variable {κ : ℝ} {s : ℕ → ℝ} [IsProbabilityMeasure μ]
    (hμ : Admits μ κ s) (G : Gate μ H L p b)
    {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c))
include J F hμ G hc ht

theorem projected (hr : ¬ Summable (D.width p) → ∀ x, D.Rich S μ p x) :
    D.Classification S μ H L p b := by
  refine ⟨sharp J G,osc_iff J D F hc ht,fun x y => ?_⟩
  by_cases hw : Summable (D.width p)
  · simpa only [hw,not_true_eq_false,or_false,true_and] using
      finite_width J D F hμ G hc ht hw x y
  have ha := unlimited J D F hμ G hc ht x y (hr hw x)
  haveI : IsProbabilityMeasure (bath μ) := by unfold bath; infer_instance
  haveI : IsProbabilityMeasure (D.law S μ x) :=
    Measure.isProbabilityMeasure_map (D.output_meas x).aemeasurable
  have hn : ¬ D.law S μ x ⟂ₘ D.law S μ y := fun hs =>
    (NeZero.ne _) (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular ha hs)
  simp [hw,ha,hn]

assert_kernel_only projected
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
