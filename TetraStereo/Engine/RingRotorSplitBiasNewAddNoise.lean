import TetraStereo.Engine.RingRotorSplitBiasNewReverse

import TetraStereo.Engine.RingRotorSplitBiasNewDelay

/-! # The ideal finite panel with independent standard Gaussian errors -/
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

def noisy (q : I → Ioi (0:ℝ)) (σ : ℝ) (p : RangeData × (I → ℝ)) :=
  fun i => p.1 (q i) + σ * p.2 i

omit [Fintype I] in
theorem noisy_meas (q : I → Ioi (0:ℝ)) (σ : ℝ) : Measurable (noisy q σ) :=
  measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply _).comp measurable_fst).add
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))

def panelLaw (P : Process μ ℱ B) (q : I → Ioi (0:ℝ)) (σ d : ℝ) :=
  ((P.curveLaw d).prod (standard I)).map (fun p => (p.1,noisy q σ p))

instance panelLaw_prob (P : Process μ ℱ B) (q : I → Ioi (0:ℝ)) (σ d : ℝ) :
    IsProbabilityMeasure (panelLaw P q σ d) :=
  Measure.isProbabilityMeasure_map (measurable_fst.prodMk (noisy_meas q σ)).aemeasurable

omit [IsProbabilityMeasure μ] in
theorem panel_fst (P : Process μ ℱ B) (q : I → Ioi (0:ℝ)) (σ d : ℝ) :
    (panelLaw P q σ d).map Prod.fst = P.curveLaw d := by
  rw [panelLaw,Measure.map_map measurable_fst (measurable_fst.prodMk (noisy_meas q σ))]
  exact measurePreserving_fst.map_eq

omit [IsProbabilityMeasure μ] in
theorem panel_snd (P : Process μ ℱ B) (q : I → Ioi (0:ℝ)) (σ d : ℝ) :
    (panelLaw P q σ d).map Prod.snd =
      ((P.curveLaw d).prod (standard I)).map (noisy q σ) := by
  rw [panelLaw,Measure.map_map measurable_snd (measurable_fst.prodMk (noisy_meas q σ))]
  rfl

theorem panel_error (P : Process μ ℱ B) (q : I → Ioi (0:ℝ)) (σ d : ℝ)
    (c : Ioi (0:ℝ)) (i : I) {u M : ℝ} (h : |(q i:ℝ)-c| + |σ| * M < u) :
    (panelLaw P q σ d).real {p | u ≤ |p.2 i - p.1 c|} ≤
      normal.real {z | M ≤ |z|} := by
  let ν := (P.curveLaw d).prod (standard I)
  have hp : ∀ᵐ a ∂P.curveLaw d, |a (q i) - a c| ≤ |(q i:ℝ)-c| := by
    refine (ae_map_iff (rangeCurve_meas.mono P.whole_sub le_rfl).aemeasurable
      (measurableSet_le (((measurable_pi_apply (q i)).sub (measurable_pi_apply c)).abs)
        measurable_const)).mpr ?_
    filter_upwards [P.drift_path d] with ω hω
    exact hω.high_lip (q i).property.le c.property.le
  have hv : MeasurePreserving Prod.fst ν (P.curveLaw d) := measurePreserving_fst
  have hz : MeasurePreserving (fun p => p.2 i) ν normal :=
    (measurePreserving_eval (fun _ : I => normal) i).comp measurePreserving_snd
  have hS : MeasurableSet {p : RangeData × (I → ℝ) | u ≤ |p.2 i - p.1 c|} :=
    measurableSet_le measurable_const (((measurable_pi_apply i).comp measurable_snd).sub
      ((measurable_pi_apply c).comp measurable_fst)).abs
  have hT : MeasurableSet {z : ℝ | M ≤ |z|} := measurableSet_le measurable_const measurable_id.abs
  rw [panelLaw,map_measureReal_apply (measurable_fst.prodMk (noisy_meas q σ)) hS,
    ← hz.map_eq,map_measureReal_apply hz.measurable hT]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hv.quasiMeasurePreserving.ae hp] with p hp'
  intro hs
  change u ≤ |p.1 (q i) + σ * p.2 i - p.1 c| at hs
  change M ≤ |p.2 i|
  by_contra! hh
  rw [add_sub_right_comm] at hs
  have hb := abs_add_le (p.1 (q i) - p.1 c) (σ * p.2 i)
  rw [abs_mul] at hb
  change |p.1 (q i) - p.1 c| ≤ |(q i:ℝ)-c| at hp'
  linarith [mul_le_mul_of_nonneg_left hh.le (abs_nonneg σ)]

assert_kernel_only panel_fst
assert_kernel_only panel_snd
assert_kernel_only panel_error
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
