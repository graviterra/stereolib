import TetraStereo.Engine.RingRotorSplitMatrixShift

/-! # Equivalence and singularity for entire split matrix records -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ι : Type*} [Fintype ι] (S : Model ι) (x y : Phase ι) (q : Record ι)
open GaussianBound

def law := (white (ι × ℕ)).map (S.positions x)

instance law_prob : IsProbabilityMeasure (S.law x) :=
  Measure.isProbabilityMeasure_map (S.measurable_positions x).aemeasurable

lemma tail_sum :
    Summable (fun j => S.shift x y j ^ 2) ↔
    Summable (fun j => ⟪S.row j, S.u x - S.u y⟫_ℝ ^ 2) := by
  rw [summable_prod_of_nonneg (fun _ => sq_nonneg _),
    summable_prod_of_nonneg (fun _ => sq_nonneg _),
    and_iff_left ((hasSum_fintype _).summable),
    and_iff_left ((hasSum_fintype _).summable)]
  refine forall_congr' fun i => ?_
  rw [← summable_nat_add_iff 1]
  rfl

/-- A change of reference launch translates the bath by a deterministic vector
array. The initial vector is finite and cannot affect the dichotomy. -/
theorem classification :
    (S.law x ≪ S.law y ↔ Summable (fun j => ⟪S.row j, S.u x - S.u y⟫_ℝ ^ 2)) ∧
    (S.law x ⟂ₘ S.law y ↔ ¬ Summable (fun j => ⟪S.row j, S.u x - S.u y⟫_ℝ ^ 2)) := by
  rw [← S.tail_sum x y]
  exact innovation (S.measurable_positions y) (S.measurable_read y)
    (S.recover y) (S.replay x y)

theorem row_energy (z : E ι) (n : ℕ) :
    ∑ i, ⟪S.row (i,n), z⟫_ℝ ^ 2 = ‖S.T (n+1) z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [S.row_dot,PiLp.smul_apply,smul_eq_mul,mul_pow,
    Real.norm_eq_abs,sq_abs]
  rw [← pow_mul,mul_comm (n+1) 2,pow_mul,neg_sq,one_pow,one_pow,one_mul]

theorem finite_cost (z : E ι) :
    Summable (fun j => ⟪S.row j, z⟫_ℝ ^ 2) ↔
    ∃ C : ℝ, ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖S.T (n+1) z‖ ^ 2 ≤ C := by
  rw [← (Equiv.prodComm ℕ ι).summable_iff]
  simp only [Function.comp_def,Equiv.prodComm_apply]
  rw [summable_prod_of_nonneg (fun _ => sq_nonneg _),
    and_iff_right (fun _ => (hasSum_fintype _).summable)]
  simp only [tsum_fintype,Prod.swap_prod_mk,S.row_energy]
  exact ⟨fun h => ⟨_,fun n => h.sum_le_tsum _ (fun _ _ => sq_nonneg _)⟩,
    fun ⟨_,h⟩ => summable_of_sum_range_le (fun _ => sq_nonneg _) h⟩

assert_kernel_only classification
assert_kernel_only row_energy
assert_kernel_only finite_cost
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
