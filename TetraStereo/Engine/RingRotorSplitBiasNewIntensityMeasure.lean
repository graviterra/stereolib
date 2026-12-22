import TetraStereo.Engine.RingRotorSplitBiasNewFullSeries

/-! # Measure identification on finite positive intervals -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c d a x : ℝ}
open SplitTime

theorem count_ico {ω : BrownianPath} (h : Extrema.Path (track atTime ω))
    (hc : 0 < c) (hd : c < d) :
    (∑' r : switches ω, (Ico c d).indicator (1 : ℝ → ℝ≥0∞) r) =
      ENNReal.ofReal (actualTurns c d ω) := by
  let T := Extrema.turns (track atTime ω) c d
  have he : (switches ω).indicator ((Ico c d).indicator (1 : ℝ → ℝ≥0∞)) =
      T.indicator 1 := by
    rw [indicator_indicator,inter_comm]
    rfl
  rw [tsum_subtype,he,← tsum_subtype,actualTurns_eq h hc hd]
  have hf := h.turns_finite hc hd.le
  change (∑' _ : T, (1 : ℝ≥0∞)) = ENNReal.ofReal (T.ncard : ℝ)
  rw [ENNReal.tsum_set_one,← hf.cast_ncard_eq]
  simp [T]

theorem Process.turnMeasure_interval (P : Process μ ℱ B) (hx : 0 < x) (hc : 0 < c)
    (hd : c < d) :
    P.turnMeasure x (Ico c d) = ENNReal.ofReal (∫ r in c..d, turnIntensity x r) := by
  obtain ⟨hi,he⟩ := P.mean_turns hx hc hd
  rw [← lintegral_indicator_one measurableSet_Ico,
    P.turnMeasure_sum hx (measurable_one.indicator measurableSet_Ico),
    ← he,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Nat.cast_nonneg _)]
  exact lintegral_congr_ae ((P.drift_path x).mono fun _ hw => count_ico hw hc hd)

def intensityMeasure (x : ℝ) :=
  volume.withDensity (fun r => ENNReal.ofReal (turnIntensity x r))

theorem intensityMeasure_interval (hx : 0 < x) (hc : 0 < c) (hd : c < d) :
    intensityMeasure x (Ico c d) = ENNReal.ofReal (∫ r in c..d, turnIntensity x r) := by
  rw [intensityMeasure,withDensity_apply _ measurableSet_Ico,
    Measure.restrict_congr_set Ico_ae_eq_Ioc,intervalIntegral.integral_of_le hd.le,
    ofReal_integral_eq_lintegral_ofReal (turnIntensity_int hx hc hd).1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact mul_nonneg (hc.trans hr.1).le (turnKernel_nonneg x r)

assert_kernel_only Process.turnMeasure_interval
end TetraStereo.Engine.RingSaddle.Wiener
