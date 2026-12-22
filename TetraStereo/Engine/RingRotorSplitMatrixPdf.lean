import TetraStereo.Engine.RingRotorSplitMatrixBlend
import TetraStereo.Engine.RingRotorSplitMatrixMarginal

/-! # The actual smoothed density is positive almost everywhere -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp

variable (P : Cusp)


def pdf (s : ℝ) := blend s (P.shape 1) (gaussianPDFReal 0 1)
def hellinger (s t : ℝ) := (∫ x, gap (fun z => √(P.pdf s z)) t x)/2

lemma normal_piece : Piece (gaussianPDFReal 0 1) :=
  ⟨measurable_gaussianPDFReal _ _,integrable_gaussianPDFReal _ _,gaussianPDFReal_nonneg _ _⟩

lemma except_one (a : ℝ) : ∀ᵐ x : ℝ, x ≠ a := by
  rw [ae_iff]
  simp

lemma shape_pos {x : ℝ} (hx : x ≠ 0) : 0 < P.shape 1 x :=
  mul_pos (mul_pos (P.coefficient_pos _) (rpow_pos_of_pos (abs_pos.mpr hx) _)) (exp_pos _)

variable [IsProbabilityMeasure P.law]

theorem shape_piece : Piece (P.shape 1) := by
  refine ⟨P.shape_meas 1,?_,P.shape_nonneg 1⟩
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) P.law := integrable_const _
  rw [law,integrable_withDensity_iff_integrable_smul' (P.shape_meas _).ennreal_ofReal (by simp)] at hi
  simpa only [ENNReal.toReal_ofReal (P.shape_nonneg _ _),smul_eq_mul,mul_one] using hi

theorem pdf_piece (s : ℝ) : Piece (P.pdf s) := P.shape_piece.pool normal_piece s

theorem pdf_positive (s : ℝ) : ∀ᵐ x : ℝ, 0 < P.pdf s x := by
  filter_upwards [P.shape_piece.slices normal_piece s,except_one 0] with x hx h₀
  refine (integral_pos_iff_support_of_nonneg (fun _ =>
    mul_nonneg (normal_piece.pos _) (P.shape_nonneg _ _)) hx).mpr ?_
  refine (show 0 < volume (univ : Set ℝ) by simp).trans_le (measure_mono_ae ?_)
  filter_upwards [except_one (x/s)] with z hz _
  have hn : x-s*z ≠ 0 := by
    intro he
    by_cases hs : s = 0
    · simp [hs,h₀] at he
    exact hz ((eq_div_iff hs).mpr (by linarith))
  exact (mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (P.shape_pos hn)).ne'

assert_kernel_only shape_piece
assert_kernel_only pdf_positive
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
