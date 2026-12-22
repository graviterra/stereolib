import TetraStereo.Engine.RingRotorSplitWienerLaplace
import TetraStereo.Engine.RingRotorSplitSwitchBrownian
import TetraStereo.Engine.RingRotorSplitExtremaLast

/-!
# The last turn and the earlier extremum

At every positive q below one, observing a later turn has conditional
probability 1-q given the full filtration at the first range q.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {E : Set Ω} {q : ℝ}

def after (B : ℝ → Ω → ℝ) (q : ℝ) := {ω | turnsSeen B q 1 ω ≠ 0}

theorem Process.after_meas (H : Process μ ℱ B) (hq : q ∈ Ioo (0:ℝ) 1) :
    MeasurableSet (after B q) :=
  (measurableSet_eq_fun ((H.sign_chain.count_meas hq.1 hq.2).mono
    (H.history_sub _) le_rfl) measurable_const).compl

theorem Process.after_mass (H : Process μ ℱ B) (hq : q ∈ Ioo (0:ℝ) 1)
    (he : MeasurableSet[H.history q] E) :
    μ.real (after B q ∩ E) = (1-q) * μ.real E := by
  have hp := H.poisson hq.1 hq.2 E he 0
  rw [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one,exp_neg,
    exp_log (one_div_pos.mpr hq.1),one_div,inv_inv] at hp
  have hh := measureReal_inter_add_diff (μ := μ) (s := E)
    (t := {ω | turnsSeen B q 1 ω = 0}) (measurableSet_eq_fun
      ((H.sign_chain.count_meas hq.1 hq.2).mono (H.history_sub _) le_rfl) measurable_const)
  rw [inter_comm]
  change μ.real (E \ {ω | turnsSeen B q 1 ω = 0}) = _
  linarith

omit [IsProbabilityMeasure μ] in
theorem Process.time_seen (H : Process μ ℱ B) (q : ℝ) :
    Measurable[H.history q] (time B q) :=
  fun _ ha => ⟨H.time_meas q ha,(H.range_stop q).seen.known (H.range_stop q) ha⟩

theorem Process.after_iff (H : Process μ ℱ B) :
    ∀ᵐ ω ∂μ, ∀ q ∈ Ioo (0:ℝ) 1, ω ∈ after B q ↔
      (Extrema.turns (track B ω) q 1).Nonempty := by
  filter_upwards [H.path,H.actual] with ω hw he
  intro q hq
  change turnsSeen B q 1 ω ≠ 0 ↔ _
  rw [he _ _ hq.1 hq.2,← Nat.pos_iff_ne_zero,ncard_pos (hw.turns_finite hq.1 hq.2.le)]

assert_kernel_only Process.after_mass
end TetraStereo.Engine.RingSaddle.Wiener
