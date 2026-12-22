import TetraStereo.Engine.RingRotorSplitStorageNoise

/-! # Finite erasures in split Langevin records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

open scoped ENNReal
variable {ι : Type*} [Fintype ι] (S : Schedule ι) (E : Finset ℕ)

/-- The errors are independent of the trajectory. They may have any joint
density on the corrupted frames that is positive almost everywhere. -/
theorem errors (hm : S.Regular) (ha : ∀ n, S.a n ≠ 0) (π ρ : Measure (Phase ι))
    [SFinite π] [SFinite ρ] (τ : Measure (Draw ι E)) [IsProbabilityMeasure τ]
    (f : Draw ι E → ℝ≥0∞) (hf : AEMeasurable f volume)
    (hp : ∀ᵐ x ∂volume, f x ≠ 0) (he : τ = volume.withDensity f) :
    (corrupt E (S.population π) τ ≪ corrupt E (S.population ρ) τ ↔
        reference S E π ≪ reference S E ρ) ∧
    (corrupt E (S.population π) τ ⟂ₘ corrupt E (S.population ρ) τ ↔
        reference S E π ⟂ₘ reference S E ρ) := by
  have h : Class τ volume := by
    rw [he]
    exact ⟨withDensity_absolutelyContinuous _ _,withDensity_absolutelyContinuous' hf hp⟩
  haveI : SFinite (S.population π) := by unfold Schedule.population; infer_instance
  haveI : SFinite (S.population ρ) := by unfold Schedule.population; infer_instance
  obtain ⟨h₁,h₂⟩ := readout E (S.population π) (S.population ρ) τ h
  rw [h₁,h₂]
  exact erasures S E hm ha π ρ

assert_kernel_only errors
end TetraStereo.Engine.RingSaddle.Split.Storage
