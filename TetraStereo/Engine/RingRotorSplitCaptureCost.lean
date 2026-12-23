import TetraStereo.Engine.RingRotorSplitCaptureFinite

/-! # The probability of any unassigned zero is at most the angular deficit -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open Mesh
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  (E : ScoreCurve μ) {s t : ℝ} {l r : ι → ℝ}

def tally (l r : ι → ℝ) (ω : Ω) := ((E.opposite l r ω).card : ℝ≥0∞)
def disagrees (l r : ι → ℝ) (i : ι) := {ω | E.Z (l i) ω * E.Z (r i) ω < 0}

omit [Fintype ι] in
theorem disagrees_meas (l r : ι → ℝ) (i : ι) : MeasurableSet (E.disagrees l r i) :=
  measurableSet_lt ((E.measurable_Z _).mul (E.measurable_Z _)) measurable_const

theorem tally_eq (l r : ι → ℝ) :
    E.tally l r = fun ω => ∑ i, (E.disagrees l r i).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  funext ω
  simp only [Set.indicator, disagrees, mem_setOf_eq, Finset.sum_boole, tally, opposite]

theorem tally_meas (l r : ι → ℝ) : Measurable (E.tally l r) := by
  rw [E.tally_eq]
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (E.disagrees_meas l r i)

theorem cost (p : Probes s t l r) (ω : Ω) :
    E.tally l r ω + (E.shortfall s t l r).indicator (fun _ => (1:ℝ≥0∞)) ω ≤
      E.zeroCount s t ω := by
  by_cases hm : ω ∈ E.shortfall s t l r
  · rw [Set.indicator_of_mem hm]
    unfold shortfall zeroCount roots at hm
    simp only [mem_setOf_eq,lt_iSup_iff] at hm
    obtain ⟨A,hA,ha⟩ := hm
    refine le_iSup_of_le A (le_iSup_of_le hA ?_)
    unfold tally
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp ha)
  · rw [Set.indicator_of_notMem hm,add_zero]
    exact (E.detect p ω).1

variable [IsProbabilityMeasure μ]

theorem tally_mean (l r : ι → ℝ) :
    ∫⁻ ω, E.tally l r ω ∂μ =
      ENNReal.ofReal (∑ i, arccos (E.covariance (l i) (r i)) / π) := by
  rw [E.tally_eq, lintegral_finset_sum _ (fun i _ =>
    measurable_const.indicator (E.disagrees_meas l r i)),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => div_nonneg (arccos_nonneg _) pi_pos.le)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← E.velocity_opposite,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact lintegral_indicator_one (E.disagrees_meas l r i)

theorem deficit (h : s < t) (p : Probes s t l r) :
    μ.real {ω | ¬ E.covered s t l r ω} ≤
      (∫ x in s..t, E.pace x) - ∑ i, arccos (E.covariance (l i) (r i)) / π := by
  have hm : NullMeasurableSet (E.shortfall s t l r) μ :=
    nullMeasurableSet_lt (E.tally_meas l r).aemeasurable (E.count_meas h)
  have hb : ENNReal.ofReal (∑ i, arccos (E.covariance (l i) (r i)) / π) +
      μ (E.shortfall s t l r) ≤ ENNReal.ofReal (∫ x in s..t, E.pace x) := by
    rw [← E.rice h,← E.tally_mean,← lintegral_indicator_one₀ hm,
      ← lintegral_add_left (E.tally_meas l r)]
    exact lintegral_mono (E.cost p)
  have hn : 0 ≤ ∫ x in s..t, E.pace x :=
    intervalIntegral.integral_nonneg h.le (fun _ _ => div_nonneg (sqrt_nonneg _) pi_pos.le)
  have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.toReal_ofReal hn,ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun _ _ => div_nonneg (arccos_nonneg _) pi_pos.le)] at hi
  refine (measureReal_mono (μ := μ) (s₂ := E.shortfall s t l r) ?_ (measure_ne_top _ _)).trans (le_sub_iff_add_le'.mpr hi)
  intro ω hw
  exact Classical.byContradiction fun hh => hw ((E.detect p ω).2 hh)

assert_kernel_only deficit
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
