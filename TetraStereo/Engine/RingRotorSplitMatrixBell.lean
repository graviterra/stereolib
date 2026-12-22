import TetraStereo.Engine.RingRotorSplitMatrixRebase

/-! # The exact Gaussian factor on the near-origin portion -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp


def bell (x : ℝ) := √(gaussianPDFReal 0 1 x)

lemma bell_prod (x t : ℝ) :
    bell (x+t) * bell x = exp (-(t^2)/8) * gaussianPDFReal 0 1 (x+t/2) := by
  have hc (z : ℝ) := gaussianPDFReal_nonneg 0 1 z
  refine (sq_eq_sq₀ (by unfold bell; positivity)
    (mul_nonneg (exp_pos _).le (hc _))).mp ?_
  rw [mul_pow,bell,bell,sq_sqrt (hc _),sq_sqrt (hc _),mul_pow]
  simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one]
  rw [mul_mul_mul_comm,← exp_add,mul_pow,← sq,sq (exp _),sq (exp _),← exp_add,← exp_add]
  ring_nf
  rw [mul_assoc,← exp_add]
  ring_nf

lemma bell_gap (t x : ℝ) : gap bell t x =
    gaussianPDFReal 0 1 (x+t) + gaussianPDFReal 0 1 x -
      2 * exp (-(t^2)/8) * gaussianPDFReal 0 1 (x+t/2) := by
  have hh (z : ℝ) : bell z ^ 2 = gaussianPDFReal 0 1 z :=
    sq_sqrt (gaussianPDFReal_nonneg _ _ _)
  rw [gap,sub_sq,hh,hh,mul_assoc,bell_prod]
  ring

theorem normal_gap (t : ℝ) : Integrable (gap bell t) ∧
    (∫ x, gap bell t x) ≤ t^2/4 := by
  have hi := integrable_gaussianPDFReal 0 1
  have hn : (∫ x, gaussianPDFReal 0 1 x) = 1 :=
    integral_gaussianPDFReal_eq_one _ one_ne_zero
  have he : gap bell t = fun x => gaussianPDFReal 0 1 (x+t) + gaussianPDFReal 0 1 x -
      2 * exp (-(t^2)/8) * gaussianPDFReal 0 1 (x+t/2) := funext (bell_gap t)
  rw [he]
  have hh := ((hi.comp_add_right (t/2)).const_mul (2 * exp (-(t^2)/8)))
  refine ⟨((hi.comp_add_right t).add hi).sub hh,?_⟩
  dsimp only
  have hf : Integrable (fun x => gaussianPDFReal 0 1 (x+t) + gaussianPDFReal 0 1 x) :=
    (hi.comp_add_right t).add hi
  rw [integral_sub hf hh,integral_add (hi.comp_add_right t) hi,
    integral_const_mul,integral_add_right_eq_self,integral_add_right_eq_self,hn]
  linarith [Real.add_one_le_exp (-(t^2)/8)]

assert_kernel_only normal_gap
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
