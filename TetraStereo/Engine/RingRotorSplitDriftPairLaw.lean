import TetraStereo.Engine.RingRotorSplitDriftPairTilt

/-! # Joint prediction of both actual extremal durations under any signed drift -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t c x q : ℝ}

theorem Process.drift_joint (P : Process μ ℱ B) (hc : 0 < c)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ℝ)
    (A : Set BrownianPath) (ha : MeasurableSet[curveData atTime c] A) :
    (∫ ω in A, exp (-(s*earlier atTime c ω + t*finalDuration atTime c ω)) ∂P.law x) =
      ∫ ω in A, shiftedPair atTime c s t (x^2/2) ω ∂P.law x := by
  have Q := P.canonical
  let g := fun ω => exp (-(s*observedEarly c ω + t*(time atTime c ω-observedEarly c ω)))
  have hg : Measurable[Q.history c] g :=
    ((measurable_const.mul (P.early_history hc)).add
      (measurable_const.mul ((Q.time_seen _).sub (P.early_history hc)))).neg.exp
  have hk := (Q.shift_seen hc hs (by positivity : 0 ≤ x^2/2) t).mono (Q.data_sub c) le_rfl
  have he (k) : g =ᵐ[P.law k] pairedDuration atTime c s t := by
    filter_upwards [P.early_record k hc] with ω hw
    simp only [g,pairedDuration,finalDuration,hw.1]
  refine (integral_congr_ae (ae_restrict_of_ae (he x).symm)).trans ?_
  rw [P.drift_test hc hg ha,P.drift_test hc hk ha,← Q.paired_tilt hc hs ht x ha]
  exact integral_congr_ae (ae_restrict_of_ae ((EventuallyEq.refl _ _).mul (he 0)))

assert_kernel_only Process.drift_joint
end TetraStereo.Engine.RingSaddle.Wiener
