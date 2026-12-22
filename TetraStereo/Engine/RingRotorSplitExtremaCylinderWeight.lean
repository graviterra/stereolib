import TetraStereo.Engine.RingRotorSplitSwitchAtoms
import TetraStereo.Engine.RingRotorSplitExtremaCylinderLater

/-!
# Pulling a past factor through a discounted transition
The scalar multiplier can be unbounded. Only its product with the
terminal observation must be integrable.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  {B : ℝ → Ω → ℝ} {X F G : Ω → ℝ} {c : ℝ} [IsProbabilityMeasure μ]

theorem Process.weighted_event_test (P : Process μ ℱ B) (hm : Measurable[P.history c] X)
    (hf : Integrable F μ) (hg : Integrable G μ) (hmG : Measurable[P.history c] G)
    (hi : Integrable (X * F) μ) (he : ∀ E, MeasurableSet[P.history c] E →
      (∫ ω in E, F ω ∂μ) = ∫ ω in E, G ω ∂μ) :
    (∫ ω, (X * F) ω ∂μ) = ∫ ω, (X * G) ω ∂μ := by
  have ht : G =ᵐ[μ] μ[F | P.history c] :=
    ae_eq_condExp_of_forall_setIntegral_eq (P.history_sub c) hf
      (fun _ _ _ => hg.integrableOn) (fun E hE _ => (he E hE).symm)
      hmG.stronglyMeasurable.aestronglyMeasurable
  rw [← integral_condExp (P.history_sub c)]
  exact integral_congr_ae ((condExp_mul_of_stronglyMeasurable_left
    hm.stronglyMeasurable hi hf).trans ((EventuallyEq.refl _ X).mul ht.symm))

assert_kernel_only Process.weighted_event_test
end TetraStereo.Engine.RingSaddle.Wiener
end
