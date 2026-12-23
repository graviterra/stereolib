import TetraStereo.Engine.RingRotorSplitExistPanel
import TetraStereo.Engine.RingRotorSplitExistPast

/-! # A continuous realization carries the independent-increment natural filtration -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace TetraStereo.Engine.RingSaddle.Wiener.Construction

variable {ν : Measure (ℚ → ℝ)} [IsProbabilityMeasure ν] {B : ℝ → (ℚ → ℝ) → ℝ}

theorem Skeleton.process (H : Skeleton ν) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t => B t ω)
    (hf : ∀ q : ℚ, B (q:ℝ) =ᵐ[ν] fun ω => ω q) :
    ∃ ℱ : Filtration ℝ (inferInstance : MeasurableSpace (ℚ → ℝ)),
      Process ν ℱ (clamped B) := by
  have hm' (t) : Measurable (clamped B t) := (hm _).sub (hm 0)
  have ht := H.tracks hc hf
  refine ⟨Filtration.natural (clamped B) (fun t => (hm' t).stronglyMeasurable),
    fun ω => by simp [clamped],fun t _ => ?_,fun ω => ?_,
    fun s t => H.increment hm' ht,?_⟩
  · exact (comap_measurable (clamped B t)).mono (le_iSup₂_of_le t le_rfl le_rfl) le_rfl
  · exact ((hc ω).comp (continuous_id.max continuous_const)).sub continuous_const
  intro s t _ hst Y hy
  refine indep_of_indep_of_le_left (H.past hm' ht hst) (hy.comap_le.trans ?_)
  let V := fun ω (r : Set.Iic s) => clamped B r ω
  apply iSup₂_le
  intro r hr
  exact ((measurable_pi_apply (⟨r,hr⟩ : Set.Iic s)).comp (comap_measurable V)).comap_le

assert_kernel_only Skeleton.process
end TetraStereo.Engine.RingSaddle.Wiener.Construction
