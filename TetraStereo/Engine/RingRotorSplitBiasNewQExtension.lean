import TetraStereo.Engine.RingRotorSplitBiasNewQLimit

/-! # A measurable everywhere-continuous extension from a fourth moment bound -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {ν : Measure Ω} {B : ℝ → Ω → ℝ}

open Dyadic

theorem rat_extension {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℚ → Ω → ℝ} {C : ℝ} (hc : 0 < C) (hmeas : ∀ t, Measurable (X t))
    (hint : ∀ s t, Integrable (fun w => (X t w-X s w)^4) μ)
    (hbound : ∀ s t, (∫ w, (X t w-X s w)^4 ∂μ) ≤ C*((t:ℝ)-(s:ℝ))^2) :
    ∃ B : ℝ → Ω → ℝ, (∀ t, Measurable (B t)) ∧
      (∀ ω, Continuous fun t => B t ω) ∧ ∀ q : ℚ, B (q:ℝ) =ᵐ[μ] X q := by
  classical
  have H : Fourth μ X C := ⟨hc,hmeas,hint,hbound⟩
  let S := (toMeasurable μ (Dyadic.regular X)ᶜ)ᶜ
  have hs : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have he : ∀ᵐ w ∂μ, w ∈ S := by
    rw [ae_iff]
    change μ Sᶜ = 0
    rw [show Sᶜ = toMeasurable μ (Dyadic.regular X)ᶜ from compl_compl _,
      measure_toMeasurable]
    exact ae_iff.mp H.regular
  have hh : S ⊆ Dyadic.regular X := by
    intro w hw
    exact not_not.mp (fun hn => hw (subset_toMeasurable μ _ hn))
  let B (t : ℝ) (w : Ω) := if w ∈ S then embed.extend (fun q => X q w) t else 0
  have hb (w) : Continuous (fun t => B t w) := by
    unfold B
    by_cases h : w ∈ S
    · simp only [if_pos h]
      exact embed.continuous_extend (Dyadic.limit (hh h))
    simp only [if_neg h]
    exact continuous_const
  have hq (q : ℚ) : B (q:ℝ) = S.indicator (X q) := by
    funext w
    by_cases h : w ∈ S
    · rw [Set.indicator_of_mem h]
      unfold B
      rw [if_pos h]
      exact embed.extend_eq' (Dyadic.limit (hh h)) q
    simp [B,h]
  refine ⟨B,?_,hb,fun q => ?_⟩
  · intro t
    haveI := embed.comap_nhds_neBot
    obtain ⟨q,hq'⟩ := exists_seq_tendsto (comap ((↑) : ℚ → ℝ) (𝓝 t))
    have ht : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 t) := tendsto_comap_iff.mp hq'
    exact measurable_of_tendsto_metrizable
      (f := fun n => B (q n:ℝ)) (fun n => by simp only [hq]; exact (hmeas _).indicator hs)
      (tendsto_pi_nhds.mpr fun w => (hb w).continuousAt.tendsto.comp ht)
  rw [hq]
  filter_upwards [he] with w hw using Set.indicator_of_mem hw _

assert_kernel_only rat_extension
end TetraStereo.Engine.RingSaddle.Wiener
