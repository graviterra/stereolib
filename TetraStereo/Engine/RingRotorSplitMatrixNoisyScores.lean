import TetraStereo.Engine.RingRotorSplitMatrixNoisyProduct
import TetraStereo.Engine.RingRotorSplitLaunchNewGaussian

/-! # Joint score on an arbitrary affine line of launch vectors -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.Parallel
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {ι A : Type} [Fintype ι] [MeasurableSpace A]
  {P : ℝ → Measure A} [∀ d, IsProbabilityMeasure (P d)] {s : A → ℝ} {j : ℝ}

def direction (u g : ι → ℝ) (d : ℝ) (i : ι) := u i + d * g i

def weighted (s : A → ℝ) (j : ℝ) (u g : ι → ℝ) (y : ι → A) :=
  ∑ i, g i * (s (y i) - j * u i)

def total (j : ℝ) (g : ι → ℝ) := ∑ i, g i ^ 2 * j

theorem weighted_law (h : GaussianExperiment P s j) (u g : ι → ℝ) (d : ℝ) :
    (Measure.pi (fun i => P (direction u g d i))).map (weighted s j u g) =
      gaussianReal (total j g * d) (total j g).toNNReal := by
  classical
  let μ (i) := P (direction u g d i)
  let f (i : ι) (y : A) := g i * (s y - j * u i)
  let X (i : ι) (y : ι → A) := f i (y i)
  have hf (i : ι) : Measurable (f i) := (h.meas.sub_const _).const_mul _
  have hm (i : ι) : Measurable (X i) := (hf i).comp (measurable_pi_apply i)
  have hi : iIndepFun X (Measure.pi μ) := iIndepFun_pi (μ := μ) (X := f) (fun i => (hf i).aemeasurable)
  have hx (i : ι) : (Measure.pi μ).map (X i) =
      gaussianReal (g i ^ 2 * j * d) (g i ^ 2 * j).toNNReal := by
    change (Measure.pi μ).map (f i ∘ Function.eval i) = _
    rw [← Measure.map_map (hf i) (measurePreserving_eval μ i).measurable,
      (measurePreserving_eval μ i).map_eq]
    change (P (direction u g d i)).map
      ((g i * ·) ∘ ((· - j * u i) ∘ s)) = _
    rw [← Measure.map_map (by fun_prop) (by have := h.meas; fun_prop),
      ← Measure.map_map (by fun_prop) h.meas, h.statistic, gaussianReal_map_sub_const,
      gaussianReal_map_const_mul,Real.toNNReal_mul (sq_nonneg _)]
    congr 1
    · unfold direction
      ring
    · exact congrArg (· * j.toNNReal) (NNReal.eq (by simp [sq_nonneg]))
  have hp (i : ι) : 0 ≤ g i ^ 2 * j := mul_nonneg (sq_nonneg _) h.nonneg
  have aux (S : Finset ι) :
      (Measure.pi μ).map (∑ i ∈ S, X i) =
        gaussianReal ((∑ i ∈ S, g i ^ 2 * j) * d) (∑ i ∈ S, g i ^ 2 * j).toNNReal := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty,zero_mul,Real.toNNReal_zero,gaussianReal_zero_var]
      exact (Measure.map_const (Measure.pi μ) (0 : ℝ)).trans (by simp)
    | @insert i S hs ih =>
      rw [Finset.sum_insert hs, Finset.sum_insert hs]
      have he := gaussianReal_add_gaussianReal_of_indepFun
        (hi.indepFun_finset_sum_of_notMem hm hs).symm (hx i) ih
      rw [he, add_mul, Real.toNNReal_add (hp i) (Finset.sum_nonneg fun j _ => hp j)]
  have he : weighted s j u g = ∑ i, X i := by ext; simp [weighted,X,f]
  rw [he]
  exact aux _

assert_kernel_only weighted_law

end TetraStereo.Engine.RingSaddle.Launch.Parallel
