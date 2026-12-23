import TetraStereo.Engine.RingRotorSplitExistBounded

/-! # Continuity of centered normal laws including zero variance -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace TetraStereo.Engine.RingSaddle.Wiener.Construction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem scale_standard {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).map (fun y => √u * y) = gaussianReal 0 u.toNNReal := by
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  exact NNReal.eq (by simp [sq_sqrt hu,Real.coe_toNNReal _ hu])

theorem normal_limit {X : ℕ → Ω → ℝ} {Z : Ω → ℝ} {u : ℕ → ℝ} {v : ℝ}
    (hx : ∀ n, Measurable (X n)) (hz : Measurable Z)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)))
    (hu : ∀ n, 0 ≤ u n) (hv : Tendsto u atTop (𝓝 v))
    (hn : ∀ n, μ.map (X n) = gaussianReal 0 (u n).toNNReal) :
    μ.map Z = gaussianReal 0 v.toNNReal := by
  have hv' : 0 ≤ v := ge_of_tendsto hv (Eventually.of_forall hu)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hf := f.continuous.measurable
  rw [integral_map hz.aemeasurable hf.aestronglyMeasurable,← scale_standard hv',
    integral_map (by fun_prop) hf.aestronglyMeasurable]
  have ha := test_limit hx ht f
  have hb := test_limit (μ := gaussianReal 0 1)
    (X := fun n y => √(u n) * y) (Z := fun y => √v * y)
    (fun n => by fun_prop) (Eventually.of_forall fun y => hv.sqrt.mul_const y) f
  refine tendsto_nhds_unique ha (hb.congr (fun n => ?_))
  rw [← integral_map (show Measurable (fun y => √(u n)*y) by fun_prop).aemeasurable
      hf.aestronglyMeasurable,← integral_map (hx n).aemeasurable hf.aestronglyMeasurable,
    hn n,scale_standard (hu n)]

assert_kernel_only normal_limit
end TetraStereo.Engine.RingSaddle.Wiener.Construction
