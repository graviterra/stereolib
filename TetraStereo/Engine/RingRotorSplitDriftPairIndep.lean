import TetraStereo.Engine.RingRotorSplitDriftPairLaw

/-! # The terminal duration is independent of the curve and earlier time jointly -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t c x q : ℝ}

theorem Process.drift_factorization (P : Process μ ℱ B) (hc : 0 < c)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ℝ)
    (A : Set BrownianPath) (ha : MeasurableSet[curveData atTime c] A) :
    (∫ ω in A, exp (-(s*earlier atTime c ω)) * exp (-(t*finalDuration atTime c ω)) ∂P.law x) =
      (∫ ω in A, exp (-(s*earlier atTime c ω)) ∂P.law x) *
       ∫ ω, exp (-(t*finalDuration atTime c ω)) ∂P.law x := by
  let q := x^2/2
  have hq : 0 ≤ q := by unfold q; positivity
  have h₁ : (∫ ω in A, exp (-(s*earlier atTime c ω)) ∂P.law x) =
      ∫ ω in A, earlyRatio atTime c s q ω ∂P.law x := by
    have h := P.drift_joint hc hs (le_refl 0) x A ha
    have hp := legKernel_pos hc (show 0 ≤ x^2/2 from hq)
    simpa only [shiftedPair,delayRatio,zero_mul,add_zero,zero_add,div_self hp.ne',mul_one] using h
  have h₂ : (∫ ω, exp (-(t*finalDuration atTime c ω)) ∂P.law x) = delayRatio c t q := by
    have h := P.drift_joint hc (le_refl 0) ht x univ MeasurableSet.univ
    simpa [shiftedPair,earlyRatio,(prior_pos _ _ _ _).ne',q] using h
  simp only [← exp_add,← neg_add]
  rw [P.drift_joint hc hs ht x A ha,h₁,h₂]
  exact integral_mul_const _ _

theorem Process.drift_gap_independent (P : Process μ ℱ B) (hc : 0 < c) (x : ℝ) :
    ProbabilityTheory.Indep
      (curveData atTime c ⊔ MeasurableSpace.comap (earlier atTime c) inferInstance)
      (MeasurableSpace.comap (finalDuration atTime c) inferInstance) (P.law x) := by
  have Q := P.canonical
  have hu : AEMeasurable (earlier atTime c) (P.law x) :=
    ((P.early_history hc).mono (Q.history_sub _) le_rfl).aemeasurable.congr
      ((P.early_record x hc).mono fun _ hw => hw.1)
  have hv : AEMeasurable (finalDuration atTime c) (P.law x) :=
    (Q.time_meas c).aemeasurable.sub hu
  refine independent_of_laplace hu hv ?_ ?_ ((Q.curve_le_history c).trans (Q.history_sub _))
    (fun _ _ hs ht => P.drift_factorization hc hs ht x)
  · filter_upwards [P.early_record x hc] with ω hw
    exact hw.1 ▸ hw.2.1
  filter_upwards [P.early_record x hc,P.drift_path x,P.drift_valid x hc] with ω hw hp hv
  change 0 ≤ time atTime c ω - earlier atTime c ω
  rw [← hw.1]
  have he : observedEarly c ω = time atTime (ranges atTime c ω 0) ω :=
    ((hp.hit_left (hv.positive 0)).comp (priorLevel_left hv)).limsup_eq
  rw [he]
  exact sub_nonneg.mpr (hp.hit_mono hv.below.le)

assert_kernel_only Process.drift_gap_independent
end TetraStereo.Engine.RingSaddle.Wiener
