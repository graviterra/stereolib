import TetraStereo.Engine.RingRotorSplitMatrixNoisyScores

/-! # Information on every affine line of a product experiment -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.Parallel
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {ι A : Type} [Fintype ι] [MeasurableSpace A]
  {P : ℝ → Measure A} [∀ d, IsProbabilityMeasure (P d)] {s : A → ℝ} {j : ℝ}

theorem parallel (h : GaussianExperiment P s j) (u g : ι → ℝ) :
    GaussianExperiment (fun d => Measure.pi (fun i => P (direction u g d i)))
      (weighted s j u g) (total j g) := by
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) h.nonneg),
    ?_, ?_, weighted_law h u g⟩
  · unfold weighted
    have := h.meas
    fun_prop
  intro d
  let f (i : ι) (x : A) := (direction u g d i - u i) * (s x - j * u i) -
    (direction u g d i - u i) ^ 2 * j / 2
  have he (i : ι) : P (direction u g d i) =
      (P (direction u g 0 i)).withDensity (fun x => ENNReal.ofReal (Real.exp (f i x))) := by
    rw [show direction u g 0 i = u i by simp [direction]]
    exact h.relative _ _
  rw [log_product (u := f) (fun _ => by have := h.meas; unfold f; fun_prop) he]
  congr 1
  funext y
  unfold tilt weighted total
  congr 2
  rw [Finset.mul_sum, Finset.mul_sum,Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold f direction
  ring

theorem total_axis [DecidableEq ι] (i : ι) (j : ℝ) :
    total j (Pi.single i 1) = j := by
  simp [total,Pi.single_apply]

assert_kernel_only parallel
assert_kernel_only total_axis

end TetraStereo.Engine.RingSaddle.Launch.Parallel
