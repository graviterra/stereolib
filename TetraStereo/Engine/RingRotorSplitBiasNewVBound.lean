import TetraStereo.Engine.RingRotorSplitBiasNewVChoice

/-! # Uniform mean weight under the full independent vector record law -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open scoped Pointwise

variable {s : ι → ℝ} {b : ι → E →L[ℝ] ℝ}

theorem work_sandwich (hs : ∀ n, s n ∈ Icc (0:ℝ) 1)
    {B m c C : ℝ} (hb : ∀ n, ‖b n‖ ≤ B)
    (h : ∀ z ∈ Icc (0:ℝ) 1, ∀ x : ℝ, |x| ≤ B*(2*m) →
      c * cost P.κ z x ≤ P.hellinger z x ∧ P.hellinger z x ≤ C * cost P.κ z x)
    {u v : E} (hu : ‖u‖ ≤ m) (hv : ‖v‖ ≤ m) :
    c * P.work s b (u-v) ≤ P.deficitSum s (rowsAt b u) (rowsAt b v) ∧
      P.deficitSum s (rowsAt b u) (rowsAt b v) ≤ C * P.work s b (u-v) := by
  have hd (n : ι) : |b n (u-v)| ≤ B*(2*m) := by
    rw [← Real.norm_eq_abs]
    exact ((b n).le_opNorm (u-v)).trans (mul_le_mul (hb n)
      (by linarith [norm_sub_le u v]) (norm_nonneg _) ((norm_nonneg _).trans (hb n)))
  unfold work deficitSum rowsAt
  simp only [Finset.mul_sum,← map_sub]
  exact ⟨Finset.sum_le_sum fun n _ => (h _ (hs n) _ (hd n)).1,
    Finset.sum_le_sum fun n _ => (h _ (hs n) _ (hd n)).2⟩

variable [FiniteDimensional ℝ E] [IsProbabilityMeasure P.law]

theorem weight_mean (hs : ∀ i, 0 ≤ s i) {c C m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {I : Finset E} (hI : P.packed s b m I) {u t : E} (hu : ‖u‖ ≤ m)
    (h₁ : P.deficitSum s (rowsAt b u) (rowsAt b t) ≤ C)
    (h₂ : ∀ v ∈ I, 512*c*P.work s b (u-v) ≤ P.deficitSum s (rowsAt b u) (rowsAt b v)) :
    (∫ x, P.weight s b c I u x ∂P.array s (rowsAt b t)) ≤
      exp C * P.seriesBound (Module.finrank ℝ E) c := by
  unfold weight
  have hi (v : E) (_ : v ∈ I) :
      Integrable (fun x => exp (c*P.work s b (u-v)) *
        exp (P.stat s (rowsAt b u) (rowsAt b v) x)) (P.array s (rowsAt b t)) :=
    (P.stat_int s (rowsAt b u) (rowsAt b v) (rowsAt b t)).const_mul _
  rw [integral_finset_sum _ hi]
  apply le_trans _ (mul_le_mul_of_nonneg_left (P.packed_sum hs hm hc hI hu) (exp_pos C).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  rw [integral_const_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (P.stat_average s (rowsAt b u) (rowsAt b v) (rowsAt b t)) (exp_pos _).le)
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [h₁,h₂ v hv]

assert_kernel_only work_sandwich
assert_kernel_only weight_mean
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
