import TetraStereo.Engine.RingRotorSplitExistScale

/-! # Fourth moments for a centered normal of arbitrary nonnegative variance -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace TetraStereo.Engine.RingSaddle.Wiener.Construction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def allowance := 1 + |∫ x, x^4 ∂gaussianReal 0 1|

theorem allowance_pos : 0 < allowance := by unfold allowance; positivity

theorem fourth {u : ℝ} {Y : Ω → ℝ} (hu : 0 ≤ u) (hy : Measurable Y)
    (hl : μ.map Y = gaussianReal 0 u.toNNReal) :
    Integrable (fun ω => Y ω ^4) μ ∧
      (∫ ω, Y ω ^4 ∂μ) ≤ allowance * u^2 := by
  have hm : Measurable (fun y : ℝ => y^4) := by fun_prop
  constructor
  · apply (integrable_map_measure hm.aestronglyMeasurable hy.aemeasurable).mp
    rw [hl]
    have hp : MemLp id (↑(4:ℕ)) (gaussianReal 0 u.toNNReal) :=
      memLp_id_gaussianReal' _ (by simp)
    simpa [Real.norm_eq_abs,Even.pow_abs (show Even (4:ℕ) from ⟨2,rfl⟩)] using hp.integrable_norm_pow'
  rw [← integral_map hy.aemeasurable hm.aestronglyMeasurable,hl,← scale_standard hu,
    integral_map (by fun_prop) hm.aestronglyMeasurable]
  simp_rw [mul_pow,show √u ^ 4 = u^2 by rw [show 4 = 2*2 by rfl,pow_mul,sq_sqrt hu]]
  rw [integral_const_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (le_add_of_nonneg_left zero_le_one)) (sq_nonneg _)

assert_kernel_only fourth
end TetraStereo.Engine.RingSaddle.Wiener.Construction
