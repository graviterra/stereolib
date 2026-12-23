import TetraStereo.Engine.RingRotorSplitDriftPairWeighted

/-! # The shifted joint transform without an unbounded reciprocal -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t c x q : ℝ}

def delayRatio (c t q : ℝ) := legKernel c (t+q) / legKernel c q
def shiftedPair (B : ℝ → Ω → ℝ) (c s t q : ℝ) (ω : Ω) :=
  earlyRatio B c s q ω * delayRatio c t q

theorem Process.shift_seen (P : Process μ ℱ B) (hc : 0 < c)
    (hs : 0 ≤ s) (hq : 0 ≤ q) (t : ℝ) :
    Measurable[switchData B c] (shiftedPair B c s t q) :=
  ((P.prior_seen hc (add_nonneg hs hq)).div (P.prior_seen hc hq)).mul_const _

theorem Process.duration_shift (P : Process μ ℱ B) (hc : 0 < c)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hq : 0 ≤ q)
    {Z : Ω → ℝ} (hz : Measurable[switchData B c] Z) {K : ℝ} (hk : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ K)
    {A : Set Ω} (ha : MeasurableSet[switchData B c] A) :
    (∫ ω in A, Z ω * pairedDuration B c (s+q) (t+q) ω ∂μ) =
      ∫ ω in A, (Z ω * shiftedPair B c s t q ω) * pairedDuration B c q q ω ∂μ := by
  have hh : ∀ᵐ ω ∂μ, ‖Z ω * shiftedPair B c s t q ω‖ ≤ K * (1 * ‖delayRatio c t q‖) := by
    filter_upwards [hk,P.summable_turns hc] with ω hk hw
    rw [norm_mul,shiftedPair,norm_mul]
    exact mul_le_mul hk (mul_le_mul_of_nonneg_right (ratio_bound hs hq hw) (norm_nonneg _))
      (by positivity) ((norm_nonneg _).trans hk)
  rw [P.duration_weighted hc (add_nonneg hs hq) (add_nonneg ht hq) hz hk ha,
    P.duration_weighted hc hq hq (hz.mul (P.shift_seen hc hs hq t)) hh ha]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hp := prior_pos B c q ω
  have hl := legKernel_pos hc hq
  unfold shiftedPair earlyRatio delayRatio
  field_simp

assert_kernel_only Process.duration_shift
end TetraStereo.Engine.RingSaddle.Wiener
