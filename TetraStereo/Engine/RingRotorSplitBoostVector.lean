import TetraStereo.Engine.RingRotorSplitBoostNatural

/-! # Independent Brownian coordinates in mass-weighted physical space -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Boost
open Launch.FiniteShift

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℝ → Ω → K → ℝ} {a : K → ℝ}

open Classical in
structure Isotropic (μ : Measure Ω) (W : ℝ → Ω → K → ℝ) : Prop where
  start : ∀ ω, W 0 ω = 0
  cont : ∀ ω, Continuous (fun t => W t ω)
  meas : ∀ t, Measurable (W t)
  gaussian : IsGaussianProcess W μ
  mean : ∀ t i, (∫ ω, W t ω i ∂μ) = 0
  cov : ∀ s t i j, covariance (fun ω => W s ω i) (fun ω => W t ω j) μ =
    if i = j then clock s t else 0

def linear (a : K → ℝ) : (K → ℝ) →L[ℝ] ℝ :=
  { toFun := score a
    map_add' := by intros; simp [score,mul_add,Finset.sum_add_distrib]
    map_smul' := by intros; simp [score,Finset.mul_sum,mul_left_comm]
    cont := by unfold score; fun_prop }

def longitudinal (a : K → ℝ) (W : ℝ → Ω → K → ℝ) (t : ℝ) (ω : Ω) := score a (W t ω)

namespace Isotropic
variable (H : Isotropic μ W)
include H

omit [IsProbabilityMeasure μ] in
lemma lp (t : ℝ) (i : K) : MemLp (fun ω => W t ω i) 2 μ :=
  ((H.gaussian.hasGaussianLaw_eval t).eval i).memLp_two

omit [IsProbabilityMeasure μ] in
lemma gaussian_proj (a : K → ℝ) : IsGaussianProcess (longitudinal a W) μ :=
  H.gaussian.comp_left (fun _ => linear a)

lemma projected_cov (a : K → ℝ) (s t : ℝ) (i : K) :
    covariance (longitudinal a W s) (fun ω => W t ω i) μ = a i * clock s t := by
  classical
  unfold longitudinal score
  rw [covariance_fun_sum_left (fun j => (H.lp s j).const_mul _) (H.lp _ _)]
  simp [covariance_const_mul_left,H.cov]

theorem longitudinal_brownian (ha : energy a = 1) : Brownian μ (longitudinal a W) := by
  refine ⟨fun ω => by simp [longitudinal,score,H.start],
    fun ω => (linear a).continuous.comp (H.cont ω),
    fun t => (measurable_score a).comp (H.meas t),H.gaussian_proj a,?_,?_⟩
  · intro t
    unfold longitudinal score
    rw [integral_finset_sum _ (fun i _ => ((H.lp t i).integrable (by norm_num)).const_mul _)]
    simp [integral_const_mul,H.mean]
  intro s t
  have hl := ((H.gaussian_proj a).hasGaussianLaw_eval s).memLp_two
  change covariance (longitudinal a W s) (fun ω => ∑ i, a i * W t ω i) μ = _
  rw [covariance_fun_sum_right (fun i => (H.lp t i).const_mul _) hl]
  simp_rw [covariance_const_mul_right,H.projected_cov,← mul_assoc,← sq]
  rw [← Finset.sum_mul,← energy,ha,one_mul]

assert_kernel_only longitudinal_brownian
end Isotropic

end TetraStereo.Engine.RingSaddle.Boost
