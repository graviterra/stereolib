import TetraStereo.Engine.RingRotorSplitDriftPairShift

/-! # A signed exponential tilt shifts both Laplace parameters by x²/2 -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t c x q : ℝ}

theorem Process.paired_tilt (P : Process μ ℱ B) (hc : 0 < c)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ℝ)
    {A : Set Ω} (ha : MeasurableSet[curveData B c] A) :
    (∫ ω in A, terminal B x c ω * pairedDuration B c s t ω ∂μ) =
      ∫ ω in A, terminal B x c ω * shiftedPair B c s t (x^2/2) ω ∂μ := by
  apply (P.curve_test_iff hc _ _).mpr _ A ha
  intro E hE
  obtain ⟨V,hV,he⟩ := P.read_location hc
  have hZ : Measurable[switchData B c] (fun ω => exp (x*V ω)) := (measurable_const.mul hV).exp
  have hb : ∀ᵐ ω ∂μ, ‖exp (x*V ω)‖ ≤ exp (|x| * c) := by
    filter_upwards [he] with ω hw
    rw [← hw,Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (P.value_bound hc.le ω) (abs_nonneg _)
  have h := P.duration_shift hc hs ht (by positivity : 0 ≤ x^2/2) hZ hb hE
  refine Eq.trans (integral_congr_ae ?_) (h.trans (integral_congr_ae ?_))
  · filter_upwards [ae_restrict_of_ae he] with ω hw
    rw [← hw,location,terminal,weight,pairedDuration,pairedDuration,finalDuration,
      ← exp_add,← exp_add]
    congr 1
    ring
  · filter_upwards [ae_restrict_of_ae he] with ω hw
    rw [← hw,location,terminal,weight,pairedDuration,finalDuration,mul_right_comm,
      ← exp_add]
    congr 2
    ring

assert_kernel_only Process.paired_tilt
end TetraStereo.Engine.RingSaddle.Wiener
