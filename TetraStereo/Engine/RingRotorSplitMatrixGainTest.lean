import TetraStereo.Engine.RingRotorSplitResponseLawGains
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Transferring opposite threshold decisions under weak convergence -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Wiener

def bitAt (y x : ℝ) : ℝ := if y < x then 1 else 0

variable {E : Type*} [TopologicalSpace E] {f g : E → ℝ} {y : ℝ}

theorem bit_stable (hf : Continuous f) {x : E} (hx : f x ≠ y) :
    ∀ᶠ z in 𝓝 x, bitAt y (f z) = bitAt y (f x) := by
  rcases lt_or_gt_of_ne hx with h|h
  · filter_upwards [(hf.tendsto x).eventually (gt_mem_nhds h)] with z hz
    simp [bitAt,h.not_gt,hz.not_gt]
  filter_upwards [(hf.tendsto x).eventually (lt_mem_nhds h)] with z hz
  simp [bitAt,h,hz]

theorem away (hf : Continuous f) (hg : Continuous g) {x : E}
    (hx : f x ≠ y) (hy : g x ≠ y) :
    x ∉ frontier {z | bitAt y (f z) ≠ bitAt y (g z)} := by
  intro hu
  let D := {z | bitAt y (f z) ≠ bitAt y (g z)}
  obtain ⟨hc,hi⟩ : x ∈ closure D ∧ x ∉ interior D := hu
  have he := (bit_stable hf hx).and (bit_stable hg hy)
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hc _ he
  apply hi
  refine mem_interior_iff_mem_nhds.mpr (he.mono fun w hw => ?_)
  exact fun hw' => hz' (hz.1.trans (hw.1.symm.trans (hw'.trans (hw.2.trans hz.2.symm))))

variable [MeasurableSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
  {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {U : ℕ → Ω → E} {Z : Ω' → E}

theorem decision_limit (hu : ∀ n, AEMeasurable (U n) μ) (hz : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure E)
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hu n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hz⟩))
    (hf : Continuous f) (hg : Continuous g) (hx : ∀ ω, f (Z ω) ≠ y) (hy : ∀ ω, g (Z ω) ≠ y) :
    Tendsto (fun n => μ.real {ω | bitAt y (f (U n ω)) ≠ bitAt y (g (U n ω))}) atTop
      (𝓝 (ν.real {ω | bitAt y (f (Z ω)) ≠ bitAt y (g (Z ω))})) := by
  let D := {z | bitAt y (f z) ≠ bitAt y (g z)}
  have hb : Measurable (bitAt y) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const
  have hd : MeasurableSet D :=
    (measurableSet_eq_fun (hb.comp hf.measurable) (hb.comp hg.measurable)).compl
  have hn : ν.map Z (frontier D) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hz isClosed_frontier.measurableSet,
      measure_eq_zero_iff_ae_notMem]
    exact ae_of_all _ fun ω => away hf hg (hx ω) (hy ω)
  have ht : Tendsto (fun n => μ.map (U n) D) atTop (𝓝 (ν.map Z D)) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hLaw hn
  simp_rw [Measure.map_apply_of_aemeasurable hz hd,Measure.map_apply_of_aemeasurable (hu _) hd] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

assert_kernel_only away
assert_kernel_only decision_limit
end TetraStereo.Engine.RingSaddle.Wiener
