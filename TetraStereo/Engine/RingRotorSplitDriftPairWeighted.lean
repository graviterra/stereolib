import TetraStereo.Engine.RingRotorSplitDriftPairBase

/-! # Multiplying the joint transform by any bounded switch statistic -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t c x q : ℝ}

def pairedDuration (B : ℝ → Ω → ℝ) (c s t : ℝ) (ω : Ω) :=
  exp (-(s*earlier B c ω + t*finalDuration B c ω))

theorem Process.duration_int (P : Process μ ℱ B) (hc : 0 < c)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : Integrable (pairedDuration B c s t) μ := by
  have hu := P.earlier_meas hc
  have hv : AEMeasurable (finalDuration B c) μ := (P.time_meas c).aemeasurable.sub hu
  refine Integrable.of_bound ((aemeasurable_const.mul hu).add
    (aemeasurable_const.mul hv)).neg.exp.aestronglyMeasurable 1 ?_
  filter_upwards [P.path,P.last_turn hc,(P.restart hc).valid hc] with ω hp hw h
  rw [pairedDuration,Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff,finalDuration,earlier,hw.1]
  exact neg_nonpos.mpr (add_nonneg (mul_nonneg hs (hp.hit_nonneg _))
    (mul_nonneg ht (sub_nonneg.mpr (hp.hit_mono h.below.le))))

theorem Process.duration_weighted (P : Process μ ℱ B) (hc : 0 < c)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    {Z : Ω → ℝ} (hz : Measurable[switchData B c] Z) {K : ℝ} (hk : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ K)
    {A : Set Ω} (ha : MeasurableSet[switchData B c] A) :
    (∫ ω in A, Z ω * pairedDuration B c s t ω ∂μ) =
      ∫ ω in A, Z ω * (priorClock B c s ω * legKernel c t) ∂μ := by
  have hh : ∀ A : Set Ω, MeasurableSet[switchData B c] A →
      (∫ ω in A, pairedDuration B c s t ω ∂μ) =
        ∫ ω in A, priorClock B c s ω * legKernel c t ∂μ :=
    (P.curve_test_iff hc _ _).mp (P.joint_curve hc hs ht)
  exact weighted_test (P.data_restart hc).sub (P.duration_int hc hs ht)
    ((P.prior_int hc hs).mul_const _) hz hk hh ha

assert_kernel_only Process.duration_weighted
end TetraStereo.Engine.RingSaddle.Wiener
