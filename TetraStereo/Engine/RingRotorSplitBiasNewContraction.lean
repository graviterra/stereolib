import TetraStereo.Engine.RingRotorSplitBiasNewMesh

import Mathlib.MeasureTheory.Integral.Layercake

/-! # Markov randomization contracts event total variation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
variable {ε : ℝ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

variable {U V : Measure X} [IsProbabilityMeasure U] [IsProbabilityMeasure V]

theorem event_bound (h : ∀ S : Set X, MeasurableSet S → |U.real S - V.real S| ≤ ε)
    {f : X → ℝ} (hf : Measurable f) (h₁ : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    |(∫ x, f x ∂U) - ∫ x, f x ∂V| ≤ ε := by
  have hi (ν : Measure X) [IsProbabilityMeasure ν] : Integrable f ν := by
    refine (integrable_const (1:ℝ)).mono hf.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs,abs_of_nonneg (h₁ x).1] using (h₁ x).2
  let p (ν : Measure X) (t : ℝ) := ν.real {x | t ≤ f x}
  have hj (ν : Measure X) [IsProbabilityMeasure ν] :
      IntegrableOn (p ν) (Ioc (0:ℝ) 1) := by
    have hm : Antitone (p ν) := fun _ _ hab => measureReal_mono (fun _ hx => hab.trans hx)
    refine (integrable_const (1:ℝ)).mono hm.measurable.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      simp only [p,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,abs_one]
      exact measureReal_le_one
  have he (ν : Measure X) [IsProbabilityMeasure ν] :
      (∫ x, f x ∂ν) = ∫ t in Ioc (0:ℝ) 1, p ν t :=
    (hi ν).integral_eq_integral_Ioc_meas_le
      (ae_of_all _ fun x => (h₁ x).1) (ae_of_all _ fun x => (h₁ x).2)
  rw [he U,he V,← integral_sub (hj U) (hj V),← Real.norm_eq_abs]
  have hm : (∫ t in Ioc (0:ℝ) 1, ‖p U t - p V t‖) ≤ ∫ _t in Ioc (0:ℝ) 1, ε := by
    apply integral_mono ((hj U).sub (hj V)).norm (integrable_const _)
    intro t
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    exact h _ (measurableSet_le (measurable_const (a := t)) hf)
  refine (norm_integral_le_integral_norm _).trans (hm.trans_eq ?_)
  rw [setIntegral_const]
  simp [Real.volume_real_Ioc]

theorem contraction (h : ∀ S : Set X, MeasurableSet S → |U.real S - V.real S| ≤ ε)
    (K : Kernel X Y) [IsMarkovKernel K] {E : Set Y} (hE : MeasurableSet E) :
    |(K ∘ₘ U).real E - (K ∘ₘ V).real E| ≤ ε := by
  have he (ν : Measure X) :
      (K ∘ₘ ν).real E = ∫ x, (K x).real E ∂ν := by
    rw [measureReal_def,Measure.bind_apply hE K.aemeasurable,
      ← integral_toReal (K.measurable_coe hE).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
    rfl
  rw [he U,he V]
  exact event_bound h (K.measurable_coe hE).ennreal_toReal
    (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)

assert_kernel_only contraction
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
