import TetraStereo.Engine.RingRotorSplitWienerProductCancel
import TetraStereo.Engine.RingRotorSplitExtremaCylinderIncrement

/-!
# Conditional joint transform of the earlier record and the final duration

Both the substitution and the cancellation are consequences of
deterministic-level transforms tested on finite sign assignments.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {C : ℝ}

variable {s t q : ℝ}

theorem Process.increment_event_at_level (P : Process μ ℱ B) (hq : 0 < q) (hqC : q ≤ C)
    (hs : 0 < s) (ht : 0 < t) (h : CylinderLaw μ B q (fun ω => exp (-(s*time B q ω)))
      (fun ω => lap (rates q (ranges B q) ω) s)) :
    ∀ A, MeasurableSet[switchData B C] A →
      (∫ ω in A, exp (-(s*time B q ω)) * increment B (√(2*t)) q C ω ∂μ) =
        ∫ ω in A, lap (rates q (ranges B q) ω) s * increment B (√(2*t)) q C ω ∂μ := by
  have hx := P.exp_seen q s
  have hy := P.clock_seen hq hs
  have ix := Integrable.of_bound (hx.mono (P.history_sub q) le_rfl).aestronglyMeasurable
    1 (P.exp_bound q hs)
  have iy := Integrable.of_bound (μ := μ) (hy.mono (P.history_sub q) le_rfl).aestronglyMeasurable
    1 (clock_bound B q hs)
  have hk : 0 < √(2*t) := by positivity
  exact P.of_cylinders (hq.trans_le hqC) (P.increment_mul_int hqC _ ix)
    (P.increment_mul_int hqC _ iy) (P.increment_cylinders_later hq hqC hk ix iy hx hy h)

variable (P : Process μ ℱ B) (hc : 0 < C)
  (h : ∀ q ∈ Ioo 0 C, ∀ s : ℝ, 0 < s → CylinderLaw μ B q
    (fun ω => exp (-(s*time B q ω))) (fun ω => lap (rates q (ranges B q) ω) s))

include P hc h

theorem Process.earlier_swap (hs : 0 < s) (ht : 0 < t) : EarlierSwap μ B C s t := by
  exact P.joint_limit hc hs ht fun q hq =>
    P.increment_event_at_level hq.1 hq.2.le hs ht (h q hq _ hs)

variable (hC : EventLaw μ B C (time B C) C)
include hC

theorem Process.final_duration_cond (ht : 0 < t) :
    μ[legDiscount B C t | switchData B C] =ᵐ[μ] fun _ => rangeFactor (√(2*t)) C :=
  P.leg_cond_of_swap hc ht (P.earlier_swap hc h ht ht) hC

theorem Process.joint_event (hs : 0 < s) (ht : 0 < t)
    (A : Set Ω) (ha : MeasurableSet[switchData B C] A) :
    (∫ ω in A, exp (-(s*earlier B C ω + t*(time B C ω - earlier B C ω))) ∂μ) =
      ∫ ω in A, lap (rates 0 (ranges B C) ω) s * rangeFactor (√(2*t)) C ∂μ := by
  simp only [neg_add,exp_add]
  exact P.joint_of_swap hc hs ht (P.earlier_swap hc h hs ht) (P.earlier_swap hc h ht ht) hC A ha

theorem Process.joint_record (hs : 0 < s) (ht : 0 < t)
    (A : Set Ω) (ha : MeasurableSet[switchData B C] A) :
    (∫ ω in A, exp (-(s*earlier B C ω + t*time B C ω)) ∂μ) =
      ∫ ω in A, lap (rates 0 (ranges B C) ω) (s+t) * rangeFactor (√(2*t)) C ∂μ := by
  rw [← P.joint_event hc h hC (add_pos hs ht) ht A ha]
  apply integral_congr_ae
  filter_upwards with ω
  congr 2
  ring

assert_kernel_only Process.final_duration_cond
assert_kernel_only Process.joint_event
assert_kernel_only Process.joint_record
end TetraStereo.Engine.RingSaddle.Wiener
