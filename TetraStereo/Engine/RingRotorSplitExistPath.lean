import TetraStereo.Engine.RingRotorSplitExistProcess
import TetraStereo.Engine.RingRotorSplitMatrixQLaw
import TetraStereo.Engine.RingRotorSplitBiasNewQExtension

/-! # Existence on the canonical rational sample space without any process input -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace TetraStereo.Engine.RingSaddle.Wiener

open Construction

theorem exists_process :
    ∃ ν : Measure (ℚ → ℝ), IsProbabilityMeasure ν ∧
      ∃ (ℱ : Filtration ℝ (inferInstance : MeasurableSpace (ℚ → ℝ))) (B : ℝ → (ℚ → ℝ) → ℝ),
        Process ν ℱ B := by
  obtain ⟨ν,hν,hz,hi,hp⟩ := rational_law
  have H : Skeleton ν := ⟨hz,hi,hp⟩
  obtain ⟨B,hm,hc,hf⟩ := rat_extension (μ := ν) (X := fun q ω => ω q) allowance_pos
    (fun q => measurable_pi_apply q) (fun s t => (H.panel s t).1) (fun s t => (H.panel s t).2)
  obtain ⟨ℱ,hℱ⟩ := H.process hm hc hf
  exact ⟨ν,hν,ℱ,clamped B,hℱ⟩

assert_kernel_only exists_process
end TetraStereo.Engine.RingSaddle.Wiener
