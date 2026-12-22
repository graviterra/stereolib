import TetraStereo.Engine.RingRotorSplitWienerSymmetry

/-!
# First attainment of the maximum as a mixture of the two record times
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {c d : ℝ}

def unitMaximumTime (B : ℝ → Ω → ℝ) (ω : Ω) :=
  Extrema.firstTime (track B ω) (Extrema.high (track B ω) 1)

omit m in
theorem first_high_choice {ω : Ω} (hp : Extrema.Path (track B ω)) :
    unitMaximumTime B ω = if ω ∈ finishUp B 1 then time B 1 ω else unitEarlier B ω := by
  have ht := hp.time_endpoint zero_lt_one
  have he := hp.endpoint zero_lt_one
  unfold unitMaximumTime
  rcases Extrema.mark_cases (track B ω) 1 with hm|hm
  · rw [hm] at he
    rw [show track B ω (Extrema.hit (track B ω) 1) = Extrema.low (track B ω) 1
      by linarith [hp.range_eq zero_le_one]] at ht
    obtain ⟨s,hs,hv⟩ := hp.high_attained 1
    have hl : Extrema.firstTime (track B ω) (Extrema.high (track B ω) 1) ≤
        Extrema.hit (track B ω) 1 :=
      (csInf_le (s := {t | 0 ≤ t ∧ track B ω t = Extrema.high (track B ω) 1})
        ⟨0,fun _ h => h.1⟩ (show s ∈ _ from ⟨hs.1,hv⟩)).trans hs.2
    simp [finishUp,hm,unitEarlier,Extrema.early,ht,min_eq_left hl]
  · rw [hm] at he
    rw [show track B ω (Extrema.hit (track B ω) 1) = Extrema.high (track B ω) 1 by linarith] at ht
    simp [finishUp,hm,time,ht]

omit [IsProbabilityMeasure μ] in
theorem halves {X : Ω → ℝ} {U : Set Ω} (hu : MeasurableSet U) (hm : AEMeasurable X μ)
    (hs : (μ.restrict U).map X = (μ.restrict Uᶜ).map X) {f : ℝ → ℝ}
    (hf : Measurable f) (hi : Integrable (fun ω => f (X ω)) μ) :
    (∫ ω in U, f (X ω) ∂μ) = (∫ ω, f (X ω) ∂μ)/2 ∧
    (∫ ω in Uᶜ, f (X ω) ∂μ) = (∫ ω, f (X ω) ∂μ)/2 := by
  have he : (∫ ω in U, f (X ω) ∂μ) = ∫ ω in Uᶜ, f (X ω) ∂μ := by
    rw [← integral_map hm.restrict hf.aestronglyMeasurable,hs,
      integral_map hm.restrict hf.aestronglyMeasurable]
  have h := integral_add_compl hu hi
  constructor <;> linarith

theorem Process.maximum_test (H : Process μ ℱ B) {f : ℝ → ℝ} (hf : Measurable f)
    (ht : Integrable (fun ω => f (time B 1 ω)) μ)
    (he : Integrable (fun ω => f (unitEarlier B ω)) μ) :
    Integrable (fun ω => f (unitMaximumTime B ω)) μ ∧
    (∫ ω, f (unitMaximumTime B ω) ∂μ) =
      (∫ ω, f (time B 1 ω) ∂μ)/2 + (∫ ω, f (unitEarlier B ω) ∂μ)/2 := by
  have hm := H.up_meas 1
  have heq : (fun ω => f (unitMaximumTime B ω)) =ᵐ[μ]
      (fun ω => (finishUp B 1).indicator (fun w => f (time B 1 w)) ω +
        (finishUp B 1)ᶜ.indicator (fun w => f (unitEarlier B w)) ω) := by
    filter_upwards [H.path] with ω hp
    rw [first_high_choice hp]
    by_cases h : ω ∈ finishUp B 1 <;> simp [h]
  refine ⟨((ht.indicator hm).add (he.indicator hm.compl)).congr heq.symm,?_⟩
  rw [integral_congr_ae heq,integral_add (ht.indicator hm) (he.indicator hm.compl),
    integral_indicator hm,integral_indicator hm.compl,
    (halves hm (H.time_meas _).aemeasurable (H.split_law zero_lt_one) hf ht).1,
    (halves hm H.early_meas H.early_split_law hf he).2]

theorem Process.maximum_duration (H : Process μ ℱ B) :
    Integrable (unitMaximumTime B) μ ∧ (∫ ω, unitMaximumTime B ω ∂μ) = 1/3 := by
  have h := H.maximum_test (f := fun x => x) measurable_id'
    (H.range_square zero_le_one).1 H.early_integrable
  rw [H.early_duration,H.duration zero_lt_one] at h
  norm_num at h
  exact h

assert_kernel_only Process.maximum_duration
end TetraStereo.Engine.RingSaddle.Wiener
