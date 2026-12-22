import TetraStereo.Engine.RingRotorSplitWienerMaximumLaw

/-!
# Conditional means and distributions of the first maximum time
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {c d : ℝ}

theorem Process.maximum_conditional (H : Process μ ℱ B) {f : ℝ → ℝ} (hf : Measurable f)
    (ht : Integrable (fun ω => f (time B 1 ω)) μ)
    (he : Integrable (fun ω => f (unitEarlier B ω)) μ) :
    (∫ ω in finishUp B 1, f (unitMaximumTime B ω) ∂μ) / μ.real (finishUp B 1) =
      (∫ ω, f (time B 1 ω) ∂μ) ∧
    (∫ ω in (finishUp B 1)ᶜ, f (unitMaximumTime B ω) ∂μ) / μ.real (finishUp B 1)ᶜ =
      (∫ ω, f (unitEarlier B ω) ∂μ) := by
  have hu := H.up_meas 1
  have h₁ : (∫ ω in finishUp B 1, f (unitMaximumTime B ω) ∂μ) =
      ∫ ω in finishUp B 1, f (time B 1 ω) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae H.path,ae_restrict_mem hu] with ω hp hw
    rw [first_high_choice hp,if_pos hw]
  have h₂ : (∫ ω in (finishUp B 1)ᶜ, f (unitMaximumTime B ω) ∂μ) =
      ∫ ω in (finishUp B 1)ᶜ, f (unitEarlier B ω) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae H.path,ae_restrict_mem hu.compl] with ω hp hw
    rw [first_high_choice hp,if_neg hw]
  rw [h₁,h₂,(H.half zero_lt_one).1,(H.half zero_lt_one).2,
    (halves hu (H.time_meas _).aemeasurable (H.split_law zero_lt_one) hf ht).1,
    (halves hu H.early_meas H.early_split_law hf he).2]
  constructor <;> ring

theorem Process.maximum_conditional_mean (H : Process μ ℱ B) :
    (∫ ω in finishUp B 1, unitMaximumTime B ω ∂μ) / μ.real (finishUp B 1) = 1/2 ∧
    (∫ ω in (finishUp B 1)ᶜ, unitMaximumTime B ω ∂μ) / μ.real (finishUp B 1)ᶜ = 1/6 := by
  have h := H.maximum_conditional (f := fun t => t) measurable_id'
    (H.range_square zero_le_one).1 H.early_integrable
  rw [H.early_duration,H.duration zero_lt_one,one_pow] at h
  exact h

assert_kernel_only Process.maximum_conditional
assert_kernel_only Process.maximum_conditional_mean
end TetraStereo.Engine.RingSaddle.Wiener
