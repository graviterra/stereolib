import TetraStereo.Engine.RingRotorSplitBiasNewTilt
import TetraStereo.Engine.RingRotorSplitWienerProductIndep

/-! # The two duration discounts, including the axes and the zero-drift limit -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t c x q : ℝ}

def legKernel (c t : ℝ) := rangeFactor (√(2*t)) c

@[simp] theorem legKernel_zero (c : ℝ) : legKernel c 0 = 1 := by
  simp [legKernel,rangeFactor]

theorem legKernel_pos (hc : 0 < c) (ht : 0 ≤ t) : 0 < legKernel c t := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  rw [legKernel,rangeFactor_of_pos (by positivity) hc]
  exact div_pos (by positivity) (sinh_pos_iff.mpr (by positivity))

omit m in
@[simp] theorem priorClock_zero (B : ℝ → Ω → ℝ) (c : ℝ) : priorClock B c 0 = fun _ => 1 := by
  funext ω
  simp [priorClock,lap,exponent]

omit m in
theorem prior_pos (B : ℝ → Ω → ℝ) (c t : ℝ) (ω : Ω) : 0 < priorClock B c t ω := exp_pos _

theorem Process.prior_seen (P : Process μ ℱ B) (hc : 0 < c) (ht : 0 ≤ t) :
    Measurable[switchData B c] (priorClock B c t) := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [priorClock_zero]; exact measurable_const
  exact P.priorClock_seen hc ht

theorem Process.prior_int (P : Process μ ℱ B) (hc : 0 < c) (ht : 0 ≤ t) :
    Integrable (priorClock B c t) μ := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [priorClock_zero]; exact integrable_const _
  exact P.priorClock_int hc ht

omit m in
theorem ratio_bound (hs : 0 ≤ s) (ht : 0 ≤ t) {ω : Ω}
    (h : Summable (fun i => (ranges B c ω i)^2)) : ‖earlyRatio B c s t ω‖ ≤ 1 := by
  rcases hs.eq_or_lt with rfl|hs
  · simp [earlyRatio,(prior_pos B c t ω).ne']
  rcases ht.eq_or_lt with rfl|ht
  · simpa [earlyRatio,Real.norm_of_nonneg (prior_pos B c s ω).le] using
      (priorClock_bounds B c hs ω).2
  exact earlyRatio_bound hs ht h

assert_kernel_only ratio_bound
assert_kernel_only legKernel_pos
end TetraStereo.Engine.RingSaddle.Wiener
