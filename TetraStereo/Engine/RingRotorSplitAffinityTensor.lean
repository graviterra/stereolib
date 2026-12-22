import TetraStereo.Engine.RingRotorCylinders
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.Tactic.Positivity

/-! # Tensorizing square-root likelihoods on finite marginals -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal
namespace TetraStereo.Engine.RingSaddle.Affinity

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X} {r : X → ℝ}

/-- A nonnegative square-root likelihood, without any smoothness assumption. -/
structure Tilt (P Q : Measure X) (r : X → ℝ) : Prop where
  meas : Measurable r
  pos : ∀ x, 0 ≤ r x
  integrable : Integrable (fun x => (r x)^2) P
  law : ∀ A, MeasurableSet A → Q.real A = ∫ x in A, (r x)^2 ∂P

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure P] in
theorem Tilt.one (h : Tilt P Q r) : ∫ x, (r x)^2 ∂P = 1 := by
  simpa using (h.law Set.univ MeasurableSet.univ).symm

omit [IsProbabilityMeasure Q] in
theorem Tilt.mean (h : Tilt P Q r) : Integrable r P := by
  apply ((integrable_const (μ := P) (1:ℝ)).add h.integrable).mono' h.meas.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (h.pos x)]
  change r x ≤ 1 + (r x)^2
  nlinarith [sq_nonneg (r x - 1)]

theorem Tilt.bounds (h : Tilt P Q r) : (∫ x, r x ∂P) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg h.pos,?_⟩
  have ha := integral_mono (h.mean.const_mul 2) ((integrable_const (1:ℝ)).add h.integrable)
    (show (fun x => 2 * r x) ≤ (fun x => (1:ℝ)) + (fun x => (r x)^2) from
      fun x => by simp only [Pi.add_apply]; nlinarith [sq_nonneg (r x - 1)])
  simp only [Pi.add_apply] at ha
  rw [integral_const_mul,integral_add (integrable_const _) h.integrable,h.one] at ha
  simp only [integral_const,probReal_univ,one_smul] at ha
  linarith

omit [IsProbabilityMeasure P] in
theorem density {u : X → ℝ} (hf : Integrable u P) (hp : ∀ x, 0 ≤ u x)
    {A : Set X} (ha : MeasurableSet A) :
    P.withDensity (fun x => ENNReal.ofReal (u x)) A =
      ENNReal.ofReal (∫ x in A, u x ∂P) := by
  rw [withDensity_apply _ ha,ofReal_integral_eq_lintegral_ofReal hf.integrableOn
    (Eventually.of_forall hp)]

variable {ι : Type*} [Fintype ι] {p q : ι → Measure X} {u : ι → X → ℝ}
    [∀ i, IsProbabilityMeasure (p i)] [∀ i, IsProbabilityMeasure (q i)]

theorem tensor (h : ∀ i, Tilt (p i) (q i) (u i)) :
    Tilt (Measure.pi p) (Measure.pi q) (fun x => ∏ i, u i (x i)) := by
  classical
  let F (x : ι → X) := ∏ i, (u i (x i))^2
  have hi : Integrable F (Measure.pi p) :=
    Integrable.fintype_prod (fun i => (h i).integrable)
  have hp (x) : 0 ≤ F x := prod_nonneg fun i _ => sq_nonneg _
  have he : (Measure.pi p).withDensity (fun x => ENNReal.ofReal (F x)) = Measure.pi q := by
    symm
    apply Measure.pi_eq
    intro t ht
    rw [density hi hp (MeasurableSet.univ_pi ht),← integral_indicator (MeasurableSet.univ_pi ht)]
    have heq : (Set.univ.pi t).indicator F =
        fun x => ∏ i, (t i).indicator (fun y => (u i y)^2) (x i) := by
      ext x
      simp only [Set.indicator, F, Fintype.prod_ite_zero,Set.mem_univ_pi]
    rw [heq,integral_fintype_prod_eq_prod (fun i => (t i).indicator (fun y => (u i y)^2))]
    simp_rw [integral_indicator (ht _),← (h _).law _ (ht _)]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => measureReal_nonneg)]
    simp [measureReal_def]
  refine ⟨Finset.measurable_prod _ (fun i _ => (h i).meas.comp (measurable_pi_apply i)),
    fun x => prod_nonneg fun i _ => (h i).pos _,?_,?_⟩
  · simpa only [← Finset.prod_pow] using hi
  · intro A hA
    rw [measureReal_def,← he,density hi hp hA,ENNReal.toReal_ofReal (integral_nonneg hp)]
    simp only [Finset.prod_pow,F]

assert_kernel_only Tilt.one
assert_kernel_only Tilt.mean
assert_kernel_only Tilt.bounds
assert_kernel_only tensor
end TetraStereo.Engine.RingSaddle.Affinity
