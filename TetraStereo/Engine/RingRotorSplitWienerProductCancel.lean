import TetraStereo.Engine.RingRotorSplitWienerProductIncrement

/-!
# Cancelling the earlier transform

At equal Laplace parameters the two discounts multiply to the completion
discount. Only pointwise cancellation is used, so no integrability
assumption on a reciprocal enters.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {C : ℝ}

variable {s t : ℝ}

def EarlierSwap (μ : Measure Ω) (B : ℝ → Ω → ℝ) (C s t : ℝ) : Prop :=
  ∀ A : Set Ω, MeasurableSet[switchData B C] A →
    (∫ ω in A, exp (-(s*earlier B C ω)) * legDiscount B C t ω ∂μ) =
      ∫ ω in A, lap (rates 0 (ranges B C) ω) s * legDiscount B C t ω ∂μ

def priorClock (B : ℝ → Ω → ℝ) (C s : ℝ) (ω : Ω) :=
  lap (rates 0 (ranges B C) ω) s

omit m in
theorem priorClock_bounds (B : ℝ → Ω → ℝ) (C : ℝ) (hs : 0 < s) (ω : Ω) :
    0 < priorClock B C s ω ∧ priorClock B C s ω ≤ 1 :=
  lap_range (modes_pos (prepend 0 (ranges B C ω))) hs

theorem Process.priorClock_seen (P : Process μ ℱ B) (hc : 0 < C) (hs : 0 < s) :
    Measurable[switchData B C] (priorClock B C s) :=
  (lap_rates_meas 0 hs).comp (P.data_restart hc).meas

theorem Process.priorClock_int (P : Process μ ℱ B) (hc : 0 < C) (hs : 0 < s) :
    Integrable (priorClock B C s) μ := by
  have hm := (P.priorClock_seen hc hs).mono (P.data_restart hc).sub le_rfl
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
  have h := priorClock_bounds B C hs ω
  exact (Real.norm_of_nonneg h.1.le).trans_le h.2

theorem Process.clock_leg_int (P : Process μ ℱ B) (hc : 0 < C) (hs : 0 < s) (ht : 0 < t) :
    Integrable (priorClock B C s * legDiscount B C t) μ := by
  refine (P.leg_int hc ht).bdd_mul (P.priorClock_int hc hs).1 (c := 1)
    (Eventually.of_forall fun ω => ?_)
  have h := priorClock_bounds B C hs ω
  exact (Real.norm_of_nonneg h.1.le).trans_le h.2

theorem Process.leg_cond_of_swap (P : Process μ ℱ B) (hc : 0 < C) (ht : 0 < t)
    (h : EarlierSwap μ B C t t) (hC : EventLaw μ B C (time B C) C) :
    μ[legDiscount B C t | switchData B C] =ᵐ[μ] fun _ => rangeFactor (√(2*t)) C := by
  let F := priorClock B C t
  let U := legDiscount B C t
  let d := rangeFactor (√(2*t)) C
  have hg := (P.data_restart hc).sub
  have hm := P.priorClock_seen hc ht
  have hi := P.clock_leg_int hc ht ht
  have hc' : (fun ω => F ω * d) =ᵐ[μ] μ[F * U | switchData B C] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hg hi
      (fun _ _ _ => ((P.priorClock_int hc ht).mul_const d).integrableOn) ?_
      (hm.mul measurable_const).stronglyMeasurable.aestronglyMeasurable
    intro A ha _
    have he : (fun ω => F ω * d) =ᵐ[μ] fun ω => lap (rates C (ranges B C) ω) t := by
      filter_upwards [P.lap_completion hc] with ω hw
      rw [hw _ ht,mul_comm (F ω)]
      exact congrArg (fun z => z * F ω) (rangeFactor_of_pos (by positivity) hc)
    have hf : (fun ω => exp (-(t*earlier B C ω)) * legDiscount B C t ω) =
        (fun ω => exp (-(t*time B C ω))) := by
      funext ω
      rw [legDiscount,← exp_add]
      congr 1
      ring
    have hv := h A ha
    rw [hf,hC _ ht _ ha] at hv
    exact (integral_congr_ae (ae_restrict_of_ae he)).trans hv
  have hh := hc'.trans (condExp_mul_of_stronglyMeasurable_left
    hm.stronglyMeasurable hi (P.leg_int hc ht))
  filter_upwards [hh] with ω hw
  exact mul_left_cancel₀ (priorClock_bounds B C ht ω).1.ne' hw.symm

theorem Process.joint_of_swap (P : Process μ ℱ B) (hc : 0 < C) (hs : 0 < s) (ht : 0 < t)
    (h : EarlierSwap μ B C s t) (hd : EarlierSwap μ B C t t)
    (hC : EventLaw μ B C (time B C) C) (A : Set Ω) (ha : MeasurableSet[switchData B C] A) :
    (∫ ω in A, exp (-(s*earlier B C ω)) * legDiscount B C t ω ∂μ) =
      ∫ ω in A, lap (rates 0 (ranges B C) ω) s * rangeFactor (√(2*t)) C ∂μ := by
  have hi := P.clock_leg_int hc hs ht
  have he := (condExp_mul_of_stronglyMeasurable_left
    (P.priorClock_seen hc hs).stronglyMeasurable hi (P.leg_int hc ht)).trans
    ((EventuallyEq.refl _ _).mul (P.leg_cond_of_swap hc ht hd hC))
  rw [h A ha]
  exact (setIntegral_condExp (P.data_restart hc).sub hi ha).symm.trans
    (integral_congr_ae (ae_restrict_of_ae he))

assert_kernel_only Process.leg_cond_of_swap
assert_kernel_only Process.joint_of_swap
end TetraStereo.Engine.RingSaddle.Wiener
