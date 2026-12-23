import TetraStereo.Engine.RingRotorSplitBiasNewWDistance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Converging together by bounded Lipschitz tests -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
variable {n j : ℕ}

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : ℕ → Ω → E} {Y : ℕ → ℕ → Ω → E} {Z : ℕ → Ω' → E} {W : Ω' → E}
theorem together (hx : ∀ n, Measurable (X n)) (hy : ∀ m n, Measurable (Y m n))
    (hz : ∀ m, Measurable (Z m)) (hw : Measurable W)
    (hc : ∀ m > 0, Tendsto (β := ProbabilityMeasure E)
      (fun n => ⟨μ.map (Y m n), Measure.isProbabilityMeasure_map (hy m n).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map (Z m), Measure.isProbabilityMeasure_map (hz m).aemeasurable⟩))
    (hl : ∀ w, Tendsto (fun m => Z m w) atTop (𝓝 (W w)))
    (hr : ∀ ε > 0, ∀ δ > 0, ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      μ.real {ω | ε < dist (X n ω) (Y m n ω)} ≤ δ) :
    Tendsto (β := ProbabilityMeasure E)
      (fun n => ⟨μ.map (X n), Measure.isProbabilityMeasure_map (hx n).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map W, Measure.isProbabilityMeasure_map hw.aemeasurable⟩) := by

  obtain ⟨w⟩ := nonempty_of_isProbabilityMeasure ν
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨D,hf⟩ ⟨k,hk⟩
  have hm := hk.continuous.measurable.aestronglyMeasurable
    (μ := ν.map W)
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_map hw.aemeasurable hm]
  simp_rw [fun n => integral_map (hx n).aemeasurable
    (hk.continuous.measurable.aestronglyMeasurable (μ := μ.map (X n)))]
  have hz' : Tendsto (fun m => ∫ ω, f (Z m ω) ∂ν) atTop (𝓝 (∫ ω, f (W ω) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => D+|f (W w)|)
      (fun m => (hk.continuous.measurable.comp (hz m)).aestronglyMeasurable) (integrable_const _)
    · exact fun m => Eventually.of_forall fun ω => test_norm _ _ hf
    exact Eventually.of_forall fun ω => hk.continuous.continuousAt.tendsto.comp (hl ω)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hD : 0 ≤ D := dist_nonneg.trans (hf (W w) (W w))
  let η := (ε/3)/((k:ℝ)+D+1)
  have hp : 0 < η := by unfold η; positivity
  have hb : k*η + D*η < ε/3 := by
    have h : η*((k:ℝ)+D+1) = ε/3 := div_mul_cancel₀ _ (by positivity)
    linarith
  have he' : 0 < ε/3 := by positivity
  obtain ⟨m,⟨hm₀,hm₁⟩,hm₂⟩ := (((eventually_gt_atTop 0).and
    (hr η hp η hp)).and (Metric.tendsto_nhds.mp hz' _ he')).exists
  have hi := tendsto_iff_forall_lipschitz_integral_tendsto.mp (hc m hm₀)
    f ⟨D,hf⟩ ⟨k,hk⟩
  simp only [ProbabilityMeasure.coe_mk] at hi
  rw [integral_map (hz m).aemeasurable hk.continuous.measurable.aestronglyMeasurable] at hi
  simp_rw [fun n => integral_map (hy m n).aemeasurable
    (hk.continuous.measurable.aestronglyMeasurable (μ := μ.map (Y m n)))] at hi
  filter_upwards [hm₁, Metric.tendsto_nhds.mp hi _ he'] with n hn ht
  have hu := (test_distance (μ := μ) (W w) (hx n) (hy m n) hf hk hp).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn hD))
  refine (dist_triangle _ (∫ ω, f (Y m n ω) ∂μ) _).trans_lt ?_
  have hs := (dist_triangle _ (∫ ω, f (Z m ω) ∂ν) _).trans_lt (add_lt_add ht hm₂)
  linarith only [hu,hb,hs]

assert_kernel_only together
end TetraStereo.Engine.RingSaddle.Width
