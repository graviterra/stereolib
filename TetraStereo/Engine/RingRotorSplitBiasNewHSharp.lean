import TetraStereo.Engine.RingRotorSplitBiasNewHGlobal
import TetraStereo.Engine.RingRotorSplitMatrixUpper

/-! # The two-sided Hellinger law for the actual smoothed kick density -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

open Power Affinity


namespace Cusp
variable (P : Cusp) [IsProbabilityMeasure P.law]

theorem translation_identity (s t : ℝ) :
    1 - overlap volume (P.pdf s) (fun x => P.pdf s (x-t)) = P.hellinger s t := by
  rw [← P.overlap_eq]
  unfold overlap
  congr 1
  conv_lhs => rw [← integral_add_right_eq_self _ t]
  apply integral_congr_ae
  filter_upwards with x
  rw [add_sub_cancel_right,mul_comm]

theorem hellinger_le_one (s t : ℝ) : P.hellinger s t ≤ 1 := by
  rw [← P.overlap_eq]
  exact sub_le_self _ (integral_nonneg fun _ => sqrt_nonneg _)

/-- The two-sided comparison on arbitrary bounded shifts. -/
theorem hellinger_bounded (hj : P.κ = 1 → P.left ≠ P.right) (L : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ t : ℝ, |t| ≤ L →
      c * cost P.κ s t ≤ P.hellinger s t ∧ P.hellinger s t ≤ C * cost P.κ s t := by
  obtain ⟨c,hc,h⟩ := P.overlap_lower hj L
  refine ⟨c,max P.upperConstant 1,hc,one_pos.trans_le (le_max_right _ _),?_⟩
  intro s hs t ht
  exact ⟨(h s hs t ht).trans_eq (P.translation_identity s t),
    (P.hellinger_upper s t hs.1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (cost_nonneg hs.1 _ _))⟩

/-- A single set of constants works simultaneously for every real shift.
No upper bound on the rows of the experiment is required. -/
theorem hellinger_global (hj : P.κ = 1 → P.left ≠ P.right) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ t : ℝ,
      c * min (cost P.κ s t) 1 ≤ P.hellinger s t ∧
        P.hellinger s t ≤ C * min (cost P.κ s t) 1 := by
  obtain ⟨c,hc,h⟩ := P.overlap_global_lower hj
  refine ⟨c,max P.upperConstant 1,hc,one_pos.trans_le (le_max_right _ _),?_⟩
  intro s hs t
  refine ⟨(h s hs t).trans_eq (P.translation_identity s t),?_⟩
  rcases le_total (cost P.κ s t) 1 with he|he
  · rw [min_eq_left he]
    exact (P.hellinger_upper s t hs.1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (cost_nonneg hs.1 _ _))
  · rw [min_eq_right he,mul_one]
    exact (P.hellinger_le_one s t).trans (le_max_right _ _)

assert_kernel_only translation_identity
assert_kernel_only hellinger_bounded
assert_kernel_only hellinger_global
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
