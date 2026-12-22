import TetraStereo.Engine.RingRotorSplitMatrixCusp

/-! # Uniform integrable control of translated compact tests -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

namespace Cusp
variable (P : Cusp) {F : ℝ → ℝ} {K M : ℝ}


def observed (F : ℝ → ℝ) (h u : ℝ) (p : ℝ × ℝ) :=
  P.shape h p.1 * F (p.1 + u*p.2)

lemma observed_meas (hF : Continuous F) (h u : ℝ) : Measurable (P.observed F h u) :=
  ((P.shape_meas h).comp measurable_fst).mul (hF.measurable.comp (by fun_prop))

def major (K M : ℝ) (p : ℝ × ℝ) :=
  ((P.coefficient (-1) + P.coefficient 1) * shell P.κ p.1) *
    (M + 2*K^2*M*p.2^2)

lemma major_integrable (K M : ℝ) :
    Integrable (P.major K M) ((volume : Measure ℝ).prod (gaussianReal 0 1)) := by
  have hz : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  exact ((shell_integrable P.small P.large).const_mul _).mul_prod
    ((integrable_const _).add (hz.integrable_sq.const_mul _))

lemma test_bound (hf : Continuous F) (hs : HasCompactSupport F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, (1+2*x^2)*|F x| ≤ M := by
  let g := fun x : ℝ => 1+2*x^2
  have hg : HasCompactSupport (g * F) := hs.mul_left
  have hc : Continuous g := by unfold g; fun_prop
  obtain ⟨A,hA⟩ := isBounded_iff_forall_norm_le.mp (hg.isCompact_range (hc.mul hf)).isBounded
  refine ⟨|A|,abs_nonneg _,fun x => ?_⟩
  have he := (hA _ (mem_range_self x)).trans (le_abs_self _)
  rwa [Real.norm_eq_abs,Pi.mul_apply,abs_mul,
    abs_of_nonneg (show 0 ≤ g x by unfold g; positivity)] at he

lemma shifted_bound (hM : ∀ x, (1+2*x^2)*|F x| ≤ M) {u : ℝ} (hK : |u| ≤ K)
    (x z : ℝ) :
    (1+x^2)*|F (x+u*z)| ≤ M + 2*K^2*M*z^2 := by
  have ha : |F (x+u*z)| ≤ M :=
    (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (by positivity))).trans
      (hM (x+u*z))
  have hh := pow_le_pow_left₀ (abs_nonneg _) hK 2
  rw [sq_abs] at hh
  have he : 1+x^2 ≤ 1+2*(x+u*z)^2 + 2*K^2*z^2 := by
    nlinarith [sq_nonneg (x+2*u*z),mul_le_mul_of_nonneg_right hh (sq_nonneg z)]
  refine (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans ?_
  rw [add_mul]
  refine add_le_add (hM _) ?_
  exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*K^2*z^2)).trans_eq (by ring)

theorem observed_bound (hM : ∀ x, (1+2*x^2)*|F x| ≤ M) {u : ℝ} (hK : |u| ≤ K)
    (h : ℝ) (p : ℝ × ℝ) : ‖P.observed F h u p‖ ≤ P.major K M p := by
  rcases p with ⟨x,z⟩
  simp only [observed,Real.norm_eq_abs,abs_mul,abs_of_nonneg (P.shape_nonneg _ _),major]
  refine (mul_le_mul_of_nonneg_right (P.upper h x) (abs_nonneg _)).trans ?_
  have hc := P.coefficient_pos (-1)
  have hd := P.coefficient_pos 1
  have he := shifted_bound hM hK x z
  rw [shell,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [mul_assoc _ |F (x+u*z)| _,mul_comm |F (x+u*z)|]
  exact mul_le_mul_of_nonneg_left he (by positivity)

assert_kernel_only observed_bound
assert_kernel_only major_integrable
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
