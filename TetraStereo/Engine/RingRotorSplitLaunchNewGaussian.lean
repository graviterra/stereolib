import TetraStereo.Engine.RingRotorSplitTesting
import TetraStereo.Engine.RingRotorGaussianBound

/-!
# Likelihood and optimal tests along any finite array of Gaussian shifts

The coordinates may index both time and physical axes. The squared Euclidean
norm of the shift is the information for the scalar interpolation between
two launches. This includes an empty array and identical alternatives.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.FiniteShift

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {ι : Type} [Fintype ι]

abbrev standard (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => normal

def energy (h : ι → ℝ) := ∑ i, h i ^ 2

def score (h w : ι → ℝ) := ∑ i, h i * w i

def translate (h : ι → ℝ) (d : ℝ) (w : ι → ℝ) := fun i => d * h i + w i

def law (h : ι → ℝ) (d : ℝ) := (standard ι).map (translate h d)

omit [Fintype ι] in
@[fun_prop] theorem measurable_translate (h : ι → ℝ) (d : ℝ) :
    Measurable (translate h d) := by
  unfold translate
  fun_prop

@[fun_prop] theorem measurable_score (h : ι → ℝ) : Measurable (score h) := by
  unfold score
  fun_prop

/-- Finite sum of the independent coordinate scores, allowing zero weights. -/
theorem score_law (h : ι → ℝ) :
    (standard ι).map (score h) = gaussianReal 0 (energy h).toNNReal := by
  classical
  let X := fun (i : ι) (w : ι → ℝ) => h i * w i
  have hm (i : ι) : Measurable (X i) := by unfold X; fun_prop
  have hi : iIndepFun X (standard ι) :=
    iIndepFun_pi (μ := fun _ : ι => normal) (X := fun i z => h i * z)
      (fun _ => by fun_prop)
  have hx (i : ι) : (standard ι).map (X i) = gaussianReal 0 ⟨h i ^ 2, sq_nonneg _⟩ := by
    change (standard ι).map ((h i * ·) ∘ Function.eval i) = _
    rw [← Measure.map_map (show Measurable (h i * ·) by fun_prop) (measurePreserving_eval (fun _ : ι => normal) i).measurable,
      (measurePreserving_eval (fun _ : ι => normal) i).map_eq]
    simp only [normal, gaussianReal_map_const_mul, mul_zero, mul_one]
  have aux (s : Finset ι) :
      (standard ι).map (∑ i ∈ s, X i) = gaussianReal 0 (∑ i ∈ s, h i ^ 2).toNNReal := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Real.toNNReal_zero, gaussianReal_zero_var]
      exact (Measure.map_const (standard ι) (0 : ℝ)).trans (by simp)
    | @insert i s hs ih =>
      rw [Finset.sum_insert hs, Finset.sum_insert hs]
      have he := gaussianReal_add_gaussianReal_of_indepFun
        (hi.indepFun_finset_sum_of_notMem hm hs).symm (hx i) ih
      rw [he, zero_add, Real.toNNReal_add (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      congr 1
      exact congrArg (· + (∑ j ∈ s, h j ^ 2).toNNReal)
        (NNReal.eq (by simp [sq_nonneg]))
  have he : score h = ∑ i, X i := by ext; simp [score, X]
  rw [he, aux]
  rfl

private abbrev ambient (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => (volume : Measure ℝ)

private def pdf (h w : ι → ℝ) := ∏ i, gaussianPDFReal (h i) 1 (w i)

private theorem product_density (h : ι → ℝ) :
    (Measure.pi fun i => gaussianReal (h i) 1) =
      (ambient ι).withDensity (fun w => ENNReal.ofReal (pdf h w)) := by
  have hi : Integrable (pdf h) (ambient ι) :=
    Integrable.fintype_prod (f := fun i => gaussianPDFReal (h i) 1)
      (fun _ => integrable_gaussianPDFReal _ _)
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ fun w =>
      Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg (h i) 1 (w i)),
    ambient, Measure.restrict_pi_pi]
  unfold pdf
  rw [integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ) (fun i => gaussianPDFReal (h i) 1),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg (h i) 1))]
  exact Finset.prod_congr rfl fun i _ =>
    (gaussianReal_apply_eq_integral (h i) one_ne_zero (s i)).symm

private theorem pdf_ratio (h w : ι → ℝ) (d : ℝ) :
    pdf (fun i => d * h i) w =
    pdf 0 w * Real.exp (d * score h w - d^2 * energy h / 2) := by
  have he : d * score h w - d^2 * energy h / 2 =
      ∑ i, (d * (h i * w i) - d^2 * h i ^ 2 / 2) := by
    rw [score, energy, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_sub_distrib]
  rw [he, pdf, pdf, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [gaussianPDFReal, NNReal.coe_one, Pi.zero_apply, sub_zero, mul_assoc,
    ← Real.exp_add]
  congr 2
  ring


theorem law_zero (h : ι → ℝ) : law h 0 = standard ι := by
  rw [law, show translate h 0 = id by ext; simp [translate], Measure.map_id]

private theorem translated_product (h : ι → ℝ) (d : ℝ) :
    law h d = Measure.pi fun i => gaussianReal (d * h i) 1 := by
  let f := fun i (z : ℝ) => d * h i + z
  have hm (i : ι) : Measurable (f i) := by unfold f; fun_prop
  haveI (i : ι) : IsProbabilityMeasure (normal.map (f i)) :=
    Measure.isProbabilityMeasure_map (hm i).aemeasurable
  exact (Measure.pi_map_pi (μ := fun _ : ι => normal) (f := f)
    (fun i => (hm i).aemeasurable)).trans (by
      simp only [normal, f, gaussianReal_map_const_add, zero_add])

/-- A one-dimensional sufficient statistic for the entire finite array. -/
theorem experiment (h : ι → ℝ) : GaussianExperiment (law h) (score h) (energy h) := by
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, measurable_score h, ?_, ?_⟩
  · intro d
    have h0 : standard ι = (ambient ι).withDensity
        (fun w => ENNReal.ofReal (pdf 0 w)) := product_density 0
    have hp : Measurable (fun w : ι → ℝ => ENNReal.ofReal (pdf 0 w)) := by
      unfold pdf
      fun_prop
    rw [translated_product, product_density, law_zero, h0, ← withDensity_mul _ hp
      (show Measurable (fun y => tilt d (energy h) (score h y)) by fun_prop)]
    congr 1
    funext w
    have hpos : 0 ≤ pdf 0 w :=
      Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (w i)
    simp only [Pi.mul_apply, tilt, pdf_ratio, ENNReal.ofReal_mul hpos]
  · intro d
    have he : score h ∘ translate h d = (energy h * d + ·) ∘ score h := by
      funext w
      simp only [Function.comp_apply, score, translate, energy, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [law, Measure.map_map (measurable_score h) (measurable_translate h d), he,
      ← Measure.map_map (by fun_prop) (measurable_score h), score_law,
      gaussianReal_map_const_add, zero_add]

assert_kernel_only score_law
assert_kernel_only experiment
end TetraStereo.Engine.RingSaddle.Launch.FiniteShift
end
