import TetraStereo.Engine.RingRotorSplitBiasNewRGlue

/-! # Merging the core and adjacent plateaux in the same mean-square estimate -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (Matches model energy)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {l s t r B c m ε : ℝ} {up : Bool} (E : ScoreCurve μ)

open Uniform (worst)
variable {a b : ℝ}

def risk (a b c : ℝ) := ∫⁻ ω, worst (E.error a b c) a b ω ∂μ

theorem penalty_meas (a b δ : ℝ) : Measurable (E.penalty a b δ) :=
  ((((E.measurable_Z a).const_mul δ).pow_const 2).ennreal_ofReal).add
    (((E.measurable_Z b).const_mul δ).pow_const 2).ennreal_ofReal

theorem penalty_mean (a b δ : ℝ) :
    (∫⁻ ω, E.penalty a b δ ω ∂μ) = ENNReal.ofReal (δ^2) + ENNReal.ofReal (δ^2) := by
  have hi (t) : (∫⁻ ω, ENNReal.ofReal ((δ * E.Z t ω)^2) ∂μ) = ENNReal.ofReal (δ^2) := by
    simp_rw [mul_pow]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((E.unit_moments t).1.integrable_sq.const_mul _)
      (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      integral_const_mul,(E.unit_moments t).2,mul_one]
  unfold penalty
  rw [lintegral_add_left (((E.measurable_Z a).const_mul δ).pow_const 2).ennreal_ofReal,
    hi,hi]

theorem risk_bound [IsProbabilityMeasure μ] (ha : a < l) (hb : r < b) (c : ℝ) :
    let δ := margin l r c
    E.risk a b c ≤ 3 * (E.risk l r c +
      ENNReal.ofReal ((π * E.primitive a l)^2) + ENNReal.ofReal ((π * E.primitive r b)^2) +
        (ENNReal.ofReal (δ^2) + ENNReal.ofReal (δ^2))) := by
  let δ := margin l r c
  refine (lintegral_mono (μ := μ) (E.extend ha.le hb.le c)).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_right _ (E.penalty_meas a b δ),
    lintegral_add_right _ (E.budget_meas r b),lintegral_add_right _ (E.budget_meas a l),E.penalty_mean]
  exact mul_le_mul_right (add_le_add (add_le_add
    (add_le_add le_rfl (E.budget_bound ha)) (E.budget_bound hb)) le_rfl) _

assert_kernel_only risk_bound
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
