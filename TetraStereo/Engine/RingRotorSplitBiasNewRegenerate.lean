import TetraStereo.Engine.RingRotorSplitBiasNewIdeal

/-! # Finite posterior kernel and coupling error for arbitrary noisy reports -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
variable [IsProbabilityMeasure μ] {δ ε : ℝ}

variable {Y : Type*} [MeasurableSpace Y] {g : Y → Tag ε}

def draw (P : Process μ ℱ B) (hg : Measurable g) : Kernel Y RangeData :=
  ⟨fun y => regen P ε (g y), (measurable_of_countable (regen P ε)).comp hg⟩

instance draw_prob (P : Process μ ℱ B) (hg : Measurable g) : IsMarkovKernel (draw P hg) :=
  ⟨fun y => regen_prob P ε (g y)⟩

theorem integral_tag (P : Process μ ℱ B) (he : 0 < ε) (hδ : δ ∈ Icc (1:ℝ) 2)
    {E : Set RangeData} (hE : MeasurableSet E) :
    (∫ a, (regen P ε (mark P ε a)).real E ∂P.curveLaw δ) ≤
      (P.curveLaw δ).real E + 3*ε := by
  have hm := mark_meas P ε
  haveI : IsProbabilityMeasure ((P.curveLaw δ).map (mark P ε)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  rw [← integral_map hm.aemeasurable
    (measurable_of_countable (fun i => (regen P ε i).real E)).aestronglyMeasurable,
    integral_fintype _ Integrable.of_finite]
  simp only [smul_eq_mul,map_measureReal_apply hm (measurableSet_singleton _)]
  exact law_tag P he hδ hE

def mismatch (P : Process μ ℱ B) (g : Y → Tag ε) :=
  {p : RangeData × Y | g p.2 ≠ mark P ε p.1}

variable {W : Measure (RangeData × Y)} [IsProbabilityMeasure W]
theorem draw_upper (P : Process μ ℱ B) (he : 0 < ε) (hδ : δ ∈ Icc (1:ℝ) 2)
    (hg : Measurable g) (hw : W.map Prod.fst = P.curveLaw δ)
    (hc : W.real (mismatch P g) ≤ ε) {E : Set RangeData} (hE : MeasurableSet E) :
    (draw P hg ∘ₘ W.map Prod.snd).real E ≤ (P.curveLaw δ).real E + 4*ε := by
  let r (i : Tag ε) := (regen P ε i).real E
  have hr : Measurable r := measurable_of_countable _
  have hm : MeasurableSet (mismatch P g) :=
    (measurableSet_eq_fun (hg.comp measurable_snd) ((mark_meas P ε).comp measurable_fst)).compl
  have hi (f : RangeData × Y → Tag ε) (hf : Measurable f) :
      Integrable (fun p => r (f p)) W := by
    refine (integrable_const (1:ℝ)).mono (hr.comp hf).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      simp only [r,Real.norm_eq_abs,abs_one,abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have h₁ := hi _ (hg.comp measurable_snd)
  have h₂ := hi _ ((mark_meas P ε).comp measurable_fst)
  have h :
      (∫ p, r (g p.2) ∂W) ≤ (∫ p, r (mark P ε p.1) ∂W) +
        ∫ p, (mismatch P g).indicator (fun _ => (1:ℝ)) p ∂W := by
    have ha := (integrable_const (1:ℝ) (μ := W)).indicator hm
    erw [← integral_add h₂ ha]
    refine integral_mono h₁ (h₂.add ha) ?_
    intro p
    dsimp only [Function.comp_apply]
    by_cases hp : p ∈ mismatch P g
    · rw [indicator_of_mem hp]
      exact le_add_of_nonneg_of_le measureReal_nonneg measureReal_le_one
    rw [indicator_of_notMem hp,add_zero,show g p.2 = mark P ε p.1 from not_not.mp hp]
  erw [integral_indicator_one hm,← integral_map measurable_fst.aemeasurable
    (hr.comp (mark_meas P ε)).aestronglyMeasurable,hw] at h
  rw [measureReal_def,Measure.bind_apply hE (draw P hg).aemeasurable,
    ← integral_toReal ((draw P hg).measurable_coe hE).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _),integral_map measurable_snd.aemeasurable
      ((draw P hg).measurable_coe hE).ennreal_toReal.aestronglyMeasurable]
  apply h.trans
  apply (add_le_add (integral_tag P he hδ hE) hc).trans
  linarith

assert_kernel_only integral_tag
assert_kernel_only draw_upper
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
