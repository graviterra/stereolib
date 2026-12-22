import TetraStereo.Engine.RingRotorSplitMissing

/-! # The common translation mode as a statistical experiment -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Boost
open Launch Missing Missing.OU Sampled

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {t : ℝ}
variable {A E R : Type} [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace R]

/-- The sole parameter is a boost in a known direction. It suffices to extract
the scalar first position from the numerical record and synthesize the
molecular phase trajectory by adjoining an independent residual path.
No regular conditional law on the full trajectory space is needed. -/
theorem strict (H : Wiener.Process μ ℱ B) (ht : 0 < t)
    (q v c : ℝ) (hc : c ≠ 0) (P : ℝ → Measure A) (Q : ℝ → Measure E)
    (p : A → ℝ) (hp : Measurable p)
    (hP : ∀ d, (P d).map p = single q t (v+c*d))
    (ν : Measure R) [IsProbabilityMeasure ν] (f : Path × R → E) (hf : Measurable f)
    (hQ : ∀ d, ((pathLaw μ B t (q,v+c*d)).prod ν).map f = Q d) :
    dominates P Q ∧ ¬ dominates Q P := by
  let a := fun d => v+c*d
  let D := fun d => pathLaw μ B t (q,d)
  haveI (d : ℝ) : IsProbabilityMeasure (D d) :=
    Measure.isProbabilityMeasure_map (delayedPath_meas H ht.le (q,d)).aemeasurable
  have h₁ : dominates P (fun d => single q t (a d)) := dominates.map hp hP
  have h₂ : dominates (fun d => D (a d)) Q :=
    (augment (fun d => D (a d)) ν).trans (dominates.map hf hQ)
  obtain ⟨hs,hn⟩ := strict_advantage q ht
  have hp' := (path_equivalent H ht).1.restrict (fun d => (q,d))
  obtain ⟨K,hK,hk⟩ := hs.trans hp'
  have h₃ : dominates (fun d => single q t (a d)) (fun d => D (a d)) :=
    ⟨K,hK,fun d => hk (a d)⟩
  refine ⟨(h₁.trans h₃).trans h₂, fun h' => hn (hp'.trans ?_)⟩
  obtain ⟨L,hL,hl⟩ := (h₂.trans h').trans h₁
  refine ⟨L,hL,fun d => ?_⟩
  have e : a ((d-v)/c) = d := by
    unfold a
    field_simp
    ring
  simpa only [e] using hl ((d-v)/c)

assert_kernel_only strict

end TetraStereo.Engine.RingSaddle.Boost
