import TetraStereo.Engine.RingRotorSplitExistRound

/-! # The rational increment data and a pathwise clamped extension -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace TetraStereo.Engine.RingSaddle.Wiener.Construction

structure Skeleton (ν : Measure (ℚ → ℝ)) : Prop where
  nonpos : ∀ q : ℚ, q ≤ 0 → ∀ᵐ ω ∂ν, ω q = 0
  increments : ∀ s t : ℚ, 0 ≤ s → s ≤ t →
    ν.map (fun ω => ω t - ω s) = gaussianReal 0 ((t:ℝ) - (s:ℝ)).toNNReal
  independent : ∀ s t : ℚ, 0 ≤ s → s ≤ t →
    IndepFun (fun ω (r : Set.Iic s) => ω r.val) (fun ω => ω t - ω s) ν

variable {ν : Measure (ℚ → ℝ)} [IsProbabilityMeasure ν] {B : ℝ → (ℚ → ℝ) → ℝ}

def clamped (B : ℝ → (ℚ → ℝ) → ℝ) (t : ℝ) (ω : ℚ → ℝ) :=
  B (max t 0) ω - B 0 ω

omit [IsProbabilityMeasure ν] in
theorem Skeleton.tracks (H : Skeleton ν)
    (hc : ∀ ω, Continuous fun t => B t ω)
    (hf : ∀ q : ℚ, B (q:ℝ) =ᵐ[ν] fun ω => ω q) :
    ∀ᵐ ω ∂ν, ∀ t : ℝ, Tendsto (fun n => ω (grid n t)) atTop (𝓝 (clamped B t ω)) := by
  filter_upwards [ae_all_iff.mpr hf,H.nonpos 0 le_rfl] with ω hω h0
  have hz : B 0 ω = 0 := by simpa using (hω 0).trans h0
  intro t
  unfold clamped
  rw [hz,sub_zero]
  exact (((hc ω).tendsto _).comp (grid_limit t)).congr (fun n => hω _)

assert_kernel_only Skeleton.tracks
end TetraStereo.Engine.RingSaddle.Wiener.Construction
