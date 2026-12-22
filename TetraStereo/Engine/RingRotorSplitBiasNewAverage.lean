import TetraStereo.Engine.RingRotorSplitBiasNewBlur

import TetraStereo.Engine.RingRotorSplitResolutionExact
import TetraStereo.Engine.RingRotorSplitResponseSandwich

/-! # Averaging a conditional Gaussian bound over an arbitrary coupling -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
variable [IsProbabilityMeasure μ] {δ ε : ℝ} {P : Process μ ℱ B}
  {I : Type} [Fintype I] {q : I → Ioi (0:ℝ)} {σ : ℝ}

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
  {U V : X → I → ℝ} {E : Set (I → ℝ)}

theorem gaussian_event (hU : Measurable U) (hE : MeasurableSet E) :
    Integrable (fun x => (addNoise I σ (U x)).real E) ν ∧
    (addNoise I σ ∘ₘ ν.map U).real E = ∫ x, (addNoise I σ (U x)).real E ∂ν := by
  have hm := ((addNoise I σ).measurable_coe hE).ennreal_toReal
  constructor
  · refine (integrable_const (1:ℝ)).mono (hm.comp hU).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      simp only [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,abs_one]
      exact measureReal_le_one
  rw [measureReal_def,Measure.bind_apply hE (addNoise I σ).aemeasurable,
    ← integral_toReal ((addNoise I σ).measurable_coe hE).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _),integral_map hU.aemeasurable hm.aestronglyMeasurable]
  rfl

theorem blur_average (hs : 0 < σ) (he : 0 ≤ ε) (hU : Measurable U) (hV : Measurable V)
    {D : Set X} (hD : MeasurableSet D)
    (h : ∀ᵐ x ∂ν, x ∉ D → ∀ i, |U x i - V x i| ≤ ε) (hE : MeasurableSet E) :
    |(addNoise I σ ∘ₘ ν.map U).real E - (addNoise I σ ∘ₘ ν.map V).real E| ≤
      ν.real D + √(Fintype.card I) * ε / (2*σ) := by
  let b := √(Fintype.card I) * ε / (2*σ)
  have hb : 0 ≤ b := by unfold b; positivity
  obtain ⟨hi,h₁⟩ := gaussian_event (σ := σ) (ν := ν) hU hE
  obtain ⟨hj,h₂⟩ := gaussian_event (σ := σ) (ν := ν) hV hE
  rw [h₁,h₂,← integral_sub hi hj,← Real.norm_eq_abs]
  have hd : Integrable (D.indicator (1 : X → ℝ)) ν :=
    (integrable_const (1:ℝ)).indicator hD
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hi.sub hj).norm (hd.add (integrable_const b)) ?_).trans_eq ?_)
  · filter_upwards [h] with x hx
    simp only [Pi.sub_apply,Pi.add_apply,Real.norm_eq_abs]
    by_cases hh : x ∈ D
    · rw [indicator_of_mem hh,Pi.one_apply]
      apply le_add_of_le_of_nonneg _ hb
      exact abs_sub_le_iff.mpr
        ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
         (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩
    rw [indicator_of_notMem hh,zero_add]
    exact blur_tv hs he (hx hh) hE
  erw [integral_add hd (integrable_const b),integral_indicator_one hD,integral_const]
  simp [b]

assert_kernel_only blur_average
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
