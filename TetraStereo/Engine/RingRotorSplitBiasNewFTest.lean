import TetraStereo.Engine.RingRotorSplitBiasNewFExp

/-! # Exponentially robust pair tests on the full sample -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
open Power Affinity
namespace Cusp
variable (P : Cusp) {ι : Type} [Fintype ι]

def stat (s a b : ι → ℝ) (x : ι → ℝ) := ∑ i, P.vote (s i) (a i) (b i) (x i)
def array (s a : ι → ℝ) := Measure.pi (fun i => P.marginal (s i) (a i))
def deficitSum (s a b : ι → ℝ) := ∑ i, P.hellinger (s i) (a i - b i)

theorem stat_flip (s a b x : ι → ℝ) : P.stat s b a x = -P.stat s a b x := by
  simp only [stat,vote,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => contest_flip _ _

variable [IsProbabilityMeasure P.law]

instance array_prob (s a : ι → ℝ) : IsProbabilityMeasure (P.array s a) := by
  unfold array
  infer_instance

theorem stat_meas (s a b : ι → ℝ) : Measurable (P.stat s a b) :=
  Finset.measurable_sum _ fun i _ => (P.vote_meas _ _ _).comp (measurable_pi_apply i)

theorem stat_int (s a b t : ι → ℝ) :
    Integrable (fun x => exp (P.stat s a b x)) (P.array s t) := by
  simp only [stat,Real.exp_sum]
  apply Integrable.fintype_prod (f := fun i x => exp (P.vote (s i) (a i) (b i) x))
  intro i
  apply (integrable_const (exp 1)).mono' (P.vote_meas _ _ _).exp.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans (contest_abs _ _))

theorem stat_average (s a b t : ι → ℝ) :
    (∫ x, exp (P.stat s a b x) ∂P.array s t) ≤
      exp (P.deficitSum s a t - P.deficitSum s a b/256) := by
  let F := fun i x => exp (P.vote (s i) (a i) (b i) x)
  have he (x) : exp (P.stat s a b x) = ∏ i, F i (x i) := Real.exp_sum _ _
  simp_rw [he]
  rw [array,integral_fintype_prod_eq_prod F,deficitSum,deficitSum,Finset.sum_div,
    ← Finset.sum_sub_distrib,Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => integral_nonneg fun _ => (exp_pos _).le)
    fun i _ => P.vote_average _ _ _ _

theorem finite_test (s a b t : ι → ℝ) :
    (P.array s t).real {x | 0 ≤ P.stat s a b x} ≤
      exp (P.deficitSum s a t - P.deficitSum s a b/256) := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (exp_pos _).le) (P.stat_int s a b t) 1
  simpa only [one_mul,Real.one_le_exp_iff] using (h.trans (P.stat_average s a b t))

assert_kernel_only finite_test
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
