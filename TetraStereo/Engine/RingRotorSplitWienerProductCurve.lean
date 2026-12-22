import TetraStereo.Engine.RingRotorSplitWienerProductJoint
import TetraStereo.Engine.RingRotorSplitExtremaTransfer
import TetraStereo.Engine.RingRotorSplitSwitchTransform

/-!
# The joint law on the entire record curve

The independent parameters are attached to the earlier time and the
remaining duration. The axis cases are included explicitly.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {C : ℝ}

variable {s t : ℝ}

def finalDuration (B : ℝ → Ω → ℝ) (C : ℝ) (ω : Ω) :=
  time B C ω - earlier B C ω

theorem Process.leg_curve (P : Process μ ℱ B) (hc : 0 < C) (ht : 0 < t)
    (A : Set Ω) (ha : MeasurableSet[curveData B C] A) :
    (∫ ω in A, exp (-(t*finalDuration B C ω)) ∂μ) =
      ∫ _ in A, rangeFactor (√(2*t)) C ∂μ := by
  refine (P.curve_test_iff hc (legDiscount B C t) (fun _ => rangeFactor (√(2*t)) C)).mpr ?_ A ha
  intro E he
  have h := P.final_duration_cond hc (fun _ hq => P.completion_cylinders hq.1)
    (P.completion_event hc) ht
  exact (setIntegral_condExp (P.data_restart hc).sub (P.leg_int hc ht) he).symm.trans
    (integral_congr_ae (ae_restrict_of_ae h))

theorem Process.joint_curve (P : Process μ ℱ B) (hc : 0 < C) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (A : Set Ω) (ha : MeasurableSet[curveData B C] A) :
    (∫ ω in A, exp (-(s*earlier B C ω + t*finalDuration B C ω)) ∂μ) =
      ∫ ω in A, lap (rates 0 (ranges B C) ω) s * rangeFactor (√(2*t)) C ∂μ := by
  rcases ht.eq_or_lt with rfl|ht
  · simp only [zero_mul,add_zero,mul_zero,sqrt_zero,rangeFactor,if_true,mul_one]
    rcases hs.eq_or_lt with rfl|hs
    · simp [lap,exponent]
    · exact (P.curve_test_iff hc _ _).mpr
        (P.early_event hc (fun _ hq => P.completion_cylinders hq.1) s hs) A ha
  rcases hs.eq_or_lt with rfl|hs
  · simpa [lap,exponent] using P.leg_curve hc ht A ha
  exact (P.curve_test_iff hc _ _).mpr
    (P.joint_event hc (fun _ hq => P.completion_cylinders hq.1)
      (P.completion_event hc) hs ht) A ha

theorem Process.discount_factorization (P : Process μ ℱ B) (hc : 0 < C)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (A : Set Ω) (ha : MeasurableSet[curveData B C] A) :
    (∫ ω in A, exp (-(s*earlier B C ω)) * exp (-(t*finalDuration B C ω)) ∂μ) =
      (∫ ω in A, exp (-(s*earlier B C ω)) ∂μ) * ∫ ω, exp (-(t*finalDuration B C ω)) ∂μ := by
  have h₁ := P.joint_curve hc hs (le_refl 0) A ha
  simp only [zero_mul,add_zero,mul_zero,sqrt_zero,rangeFactor,if_true,mul_one] at h₁
  have h₂ := P.joint_curve hc (le_refl 0) ht univ MeasurableSet.univ
  have he : (∫ ω, exp (-(t*finalDuration B C ω)) ∂μ) = rangeFactor (√(2*t)) C := by
    simpa [lap,exponent] using h₂
  simp only [← exp_add,← neg_add]
  rw [P.joint_curve hc hs ht A ha,h₁,he,integral_mul_const]

assert_kernel_only Process.joint_curve
assert_kernel_only Process.discount_factorization
end TetraStereo.Engine.RingSaddle.Wiener
