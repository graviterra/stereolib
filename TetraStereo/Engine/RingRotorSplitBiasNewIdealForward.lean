import TetraStereo.Engine.RingRotorSplitBiasNewIdealLaw

/-! # The ideal panel is an exact garbling of the observed curve -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open Launch Launch.FiniteShift
variable [IsProbabilityMeasure μ] {ε : ℝ} {P : Process μ ℱ B}
  {I : Type} [Fintype I] {q : I → Ioi (0:ℝ)} {σ : ℝ}

def sample (q : I → Ioi (0:ℝ)) (σ : ℝ) : Kernel RangeData (I → ℝ) where
  toFun a := (standard I).map (fun z => noisy q σ (a,z))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    have hf (a : RangeData) : Measurable (fun z => noisy q σ (a,z)) :=
      (noisy_meas q σ).comp (measurable_const.prodMk measurable_id)
    simp only [Measure.map_apply (hf _) hE]
    exact measurable_measure_prodMk_left ((noisy_meas q σ) hE)

instance sample_prob (q : I → Ioi (0:ℝ)) (σ : ℝ) : IsMarkovKernel (sample q σ) := by
  refine ⟨fun a => ?_⟩
  exact Measure.isProbabilityMeasure_map ((noisy_meas q σ).comp
    (measurable_const.prodMk measurable_id)).aemeasurable

omit [IsProbabilityMeasure μ] in
theorem panel_exact (P : Process μ ℱ B) (q : I → Ioi (0:ℝ)) (σ d : ℝ) :
    (sample q σ ∘ₘ P.curveLaw d) = (panelLaw P q σ d).map Prod.snd := by
  ext E hE
  rw [panel_snd,Measure.map_apply (noisy_meas q σ) hE,
    Measure.bind_apply hE (sample q σ).aemeasurable,Measure.prod_apply ((noisy_meas q σ) hE)]
  refine lintegral_congr fun a => ?_
  exact Measure.map_apply ((noisy_meas q σ).comp
    (measurable_const.prodMk measurable_id)) hE

theorem panel_forward (P : Process μ ℱ B) (q : I → Ioi (0:ℝ)) (σ : ℝ) :
    deficiency P.curveLaw (fun d => (panelLaw P q σ d).map Prod.snd) = 0 := by
  haveI hp (d : ℝ) : IsProbabilityMeasure ((panelLaw P q σ d).map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  apply le_antisymm _ (bounds _ _).1
  refine Resolution.upper ⟨le_rfl,sample q σ,inferInstance,?_⟩
  intro d _ E _
  rw [panel_exact]
  simp

assert_kernel_only panel_exact
assert_kernel_only panel_forward
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
