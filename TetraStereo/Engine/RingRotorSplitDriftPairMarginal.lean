import TetraStereo.Engine.RingRotorSplitDriftPairExplicit

/-! # Completion and first attainment as diagonal and axial transform values -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t c x q : ℝ}


theorem Process.drift_completion (P : Process μ ℱ B) (hc : 0 < c) (hs : 0 ≤ s) (x : ℝ) :
    (P.law x)[fun ω => exp (-(s*time atTime c ω)) | curveData atTime c] =ᵐ[P.law x]
      fun ω => shiftFactor x s c * ∏' r : Extrema.turns (track atTime ω) 0 c,
        shiftFactor x s r := by
  have he : (fun ω => exp (-(s*time atTime c ω))) = pairedDuration atTime c s s := by
    funext ω
    rw [pairedDuration,finalDuration]
    congr 1
    ring
  rw [he]
  exact P.drift_product hc hs hs x

theorem Process.drift_attainment (P : Process μ ℱ B) (hc : 0 < c) (hs : 0 ≤ s) (x : ℝ) :
    (P.law x)[fun ω => exp (-(s*earlier atTime c ω)) | curveData atTime c] =ᵐ[P.law x]
      fun ω => ∏' r : Extrema.turns (track atTime ω) 0 c, shiftFactor x s r := by
  have he : (fun ω => exp (-(s*earlier atTime c ω))) = pairedDuration atTime c s 0 := by
    ext
    simp [pairedDuration]
  rw [he]
  simpa only [shiftFactor_zero x hc,one_mul] using
    P.drift_product hc hs (le_refl 0) x

theorem Process.drift_last_delay (P : Process μ ℱ B) (hc : 0 < c) (ht : 0 ≤ t) (x : ℝ) :
    (P.law x)[fun ω => exp (-(t*finalDuration atTime c ω)) | curveData atTime c] =ᵐ[P.law x]
      fun _ => shiftFactor x t c := by
  have he : (fun ω => exp (-(t*finalDuration atTime c ω))) = pairedDuration atTime c 0 t := by
    ext
    simp [pairedDuration]
  rw [he]
  filter_upwards [P.drift_joint_cond hc (le_refl 0) ht x] with ω hw
  rw [hw,shiftedPair,earlyRatio,zero_add,div_self (prior_pos ..).ne',one_mul,delay_eq]

assert_kernel_only Process.drift_completion
assert_kernel_only Process.drift_attainment
assert_kernel_only Process.drift_last_delay
end TetraStereo.Engine.RingSaddle.Wiener
