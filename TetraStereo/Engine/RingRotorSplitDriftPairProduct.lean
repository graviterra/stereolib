import TetraStereo.Engine.RingRotorSplitDriftPairCond

/-! # The signed-drift hyperbolic factor and the product over the observed turns -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t c x q : ℝ}


def shiftFactor (x s r : ℝ) := rangeFactor (√(x^2+2*s)) r / rangeFactor x r

theorem rangeFactor_abs (x r : ℝ) : rangeFactor |x| r = rangeFactor x r := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  simp [rangeFactor]

theorem delay_eq (x t c : ℝ) : delayRatio c t (x^2/2) = shiftFactor x t c := by
  rw [delayRatio,legKernel,legKernel,show 2*(t+x^2/2)=x^2+2*t by ring,
    show 2*(x^2/2)=x^2 by ring,sqrt_sq_eq_abs,rangeFactor_abs,shiftFactor]

theorem shiftFactor_zero (x : ℝ) (hc : 0 < c) : shiftFactor x 0 c = 1 := by
  rw [← delay_eq,delayRatio,zero_add,div_self (legKernel_pos hc (by positivity)).ne']

omit m in
theorem prior_product {ω : Ω} (hr : Summable (fun n => ranges B c ω n ^ 2)) (hs : 0 ≤ s) :
    HasProd (fun n => legKernel (ranges B c ω n) s) (priorClock B c s ω) := by
  rcases hs.eq_or_lt with rfl|hs
  · simp
  rw [priorClock,lap_rates hr hs 0,rangeFactor_zero,one_mul]
  exact (lap_hasProd hr hs).multipliable.hasProd

omit m in
theorem ratio_product {ω : Ω} (hr : Summable (fun n => ranges B c ω n ^ 2))
    (hs : 0 ≤ s) (x : ℝ) :
    HasProd (fun n => shiftFactor x s (ranges B c ω n)) (earlyRatio B c s (x^2/2) ω) := by
  have hq : 0 ≤ x^2/2 := by positivity
  have h := prior_product hr (add_nonneg hs hq)
  have k := prior_product hr hq
  unfold HasProd at *
  simpa only [← delay_eq,delayRatio,earlyRatio,Finset.prod_div_distrib] using
    h.div k (prior_pos B c (x^2/2) ω).ne'

theorem Process.shifted_pair_eq (P : Process μ ℱ B) (hc : 0 < c)
    (hs : 0 ≤ s) (t x : ℝ) :
    shiftedPair atTime c s t (x^2/2) =ᵐ[P.law x]
      fun ω => shiftFactor x t c * ∏' r : Extrema.turns (track atTime ω) 0 c,
        shiftFactor x s r := by
  filter_upwards [P.drift_square x hc,P.drift_enumeration x hc,P.drift_valid x hc] with ω hr he hv
  rw [shiftedPair,delay_eq,← he,tprod_range _ hv.ordered.injective,mul_comm,
    (ratio_product hr hs x).tprod_eq]

theorem Process.drift_product (P : Process μ ℱ B) (hc : 0 < c)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ℝ) :
    (P.law x)[pairedDuration atTime c s t | curveData atTime c] =ᵐ[P.law x]
      fun ω => shiftFactor x t c * ∏' r : Extrema.turns (track atTime ω) 0 c,
        shiftFactor x s r :=
  (P.drift_joint_cond hc hs ht x).trans (P.shifted_pair_eq hc hs t x)

assert_kernel_only ratio_product
assert_kernel_only Process.drift_product
end TetraStereo.Engine.RingSaddle.Wiener
