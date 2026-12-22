import TetraStereo.Engine.RingRotorSplitMatrixNonlinear
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # A single integrable majorant at the origin and at infinity -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust


def shell (κ x : ℝ) := |x|^(κ-1) / (1+x^2)

lemma shell_meas (κ : ℝ) : Measurable (shell κ) := by
  unfold shell
  fun_prop

lemma shell_nonneg (κ x : ℝ) : 0 ≤ shell κ x := by
  unfold shell
  positivity

lemma shell_half {κ : ℝ} (hk : 0 < κ) (hu : κ < 2) :
    IntegrableOn (shell κ) (Ioi 0) := by
  have hi : IntegrableOn (shell κ) (Ioo 0 1) := by
    refine Integrable.mono' ((intervalIntegral.integrableOn_Ioo_rpow_iff
      (s := κ-1) zero_lt_one).mpr (by linarith)) (shell_meas κ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (shell_nonneg _ _),shell,abs_of_pos hx.1]
    exact div_le_self (rpow_nonneg hx.1.le _) (le_add_of_nonneg_right (sq_nonneg _))
  have ho : IntegrableOn (shell κ) (Ioi 1) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt
      (a := κ-1-2) (by linarith) zero_lt_one) (shell_meas κ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hp := zero_lt_one.trans (mem_Ioi.mp hx)
    rw [Real.norm_of_nonneg (shell_nonneg _ _),shell,abs_of_pos hp,rpow_sub hp (κ-1) 2,rpow_two]
    exact div_le_div_of_nonneg_left (rpow_nonneg hp.le _) (sq_pos_of_pos hp)
      (le_add_of_nonneg_left zero_le_one)
  have hh : IntegrableOn (shell κ) (Icc 0 1) := (integrableOn_Icc_iff_integrableOn_Ioo).mpr hi
  refine (hh.union ho).mono_set ?_
  intro x hx
  rcases le_or_gt x 1 with h|h
  · exact .inl ⟨(mem_Ioi.mp hx).le,h⟩
  exact .inr h

theorem shell_integrable {κ : ℝ} (hk : 0 < κ) (hu : κ < 2) : Integrable (shell κ) := by
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_,shell_half hk hu⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def,neg_preimage,neg_Iio,neg_zero,shell,abs_neg,neg_sq]
  exact shell_half hk hu

assert_kernel_only shell_integrable
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
