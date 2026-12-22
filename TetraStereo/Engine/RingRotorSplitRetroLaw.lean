import TetraStereo.Engine.RingRotorSplitRetroCost

/-! # Weak convergence via a cost dominating the output discrepancy -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open TopologicalSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}
variable {Ω' E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {x : ℕ → Ω → E} {x' : Ω' → E} {G : ℕ → Set Ω}

variable {F : Type*} [MetricSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] [Zero F]
    {z : ℕ → Ω → F} {z' : Ω' → F} {c : ℕ → Ω → ℝ} {c' : Ω' → ℝ}

theorem CostLimit.weak (H : CostLimit μ ν x x' G z z' c c') (W : WeakInput μ ν x x' G) :
    Tendsto (β := ProbabilityMeasure F)
      (fun n => ⟨μ.map (z n), Measure.isProbabilityMeasure_map (H.mz n)⟩) atTop
      (𝓝 ⟨ν.map z', Measure.isProbabilityMeasure_map H.mz'⟩) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨D,hf⟩ ⟨k,hk⟩
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_map H.mz' hk.continuous.measurable.aestronglyMeasurable]
  simp_rw [fun n => integral_map (H.mz n) hk.continuous.measurable.aestronglyMeasurable]
  apply tendsto_order.mpr
  refine ⟨fun _ hb => H.lower W hf hk hb,?_⟩
  intro b hb
  have hf' : ∀ x y, dist (-f x) (-f y) ≤ D :=
    fun x y => by rw [dist_neg_neg]; exact hf x y
  have hb' : -b < ∫ ω, -f (z' ω) ∂ν := by rw [integral_neg]; linarith
  have h := H.lower W (f := fun y => -f y) hf' hk.neg hb'
  filter_upwards [h] with n hn
  rw [integral_neg] at hn
  exact neg_lt_neg_iff.mp hn

assert_kernel_only CostLimit.weak

end TetraStereo.Engine.RingSaddle.Depth
