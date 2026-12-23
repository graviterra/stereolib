import TetraStereo.Engine.RingRotorSplitBiasNewRGlueMean

/-! # Moving the rotation center to the observed response root -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (Matches model energy)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {l s t r B c m ε : ℝ} {up : Bool} (E : ScoreCurve μ)

open Uniform (worst)

private theorem weight_shift (x y : ℝ) :
    |leftWeight x-leftWeight y| ≤ |x-y| ∧ |rightWeight x-rightWeight y| ≤ |x-y| := by
  have h : (leftWeight x-leftWeight y)^2 + (rightWeight x-rightWeight y)^2 ≤ (x-y)^2/2 := by
    rcases lt_trichotomy x y with h|h|h
    · have hu := vector_gap h 0
      simp only [sub_zero] at hu
      linarith only [hu]
    · simp [h]
    simpa only [sub_zero] using vector_gap h 0
  have hd (a b : ℝ) (h : a^2+b^2 ≤ (x-y)^2/2) : |a| ≤ |x-y| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]
    linarith only [h,sq_nonneg b,sq_nonneg (x-y)]
  exact ⟨hd _ _ h,hd _ _ (by linarith only [h] : (rightWeight x-rightWeight y)^2 +
    (leftWeight x-leftWeight y)^2 ≤ (x-y)^2/2)⟩

theorem move (l r c u : ℝ) (w : Ω) :
    worst (E.error l r u) l r w ≤ 3 *
      (worst (E.error l r c) l r w + E.penalty l r |u-c| w) := by
  refine iSup_le fun x => iSup_le fun hx => ?_
  have he : E.error l r u x w = E.error l r c x w +
      (leftWeight (x-c)-leftWeight (x-u))*E.Z l w +
      (rightWeight (x-c)-rightWeight (x-u))*E.Z r w := by unfold error; ring
  have hu : ENNReal.ofReal (E.error l r c x w ^ 2) ≤ worst (E.error l r c) l r w :=
    le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  have hv := weight_shift (x-c) (x-u)
  rw [show x-c-(x-u) = u-c by ring] at hv
  rw [he,penalty,← add_assoc]
  exact triple _ _ _ hu (damp hv.1) (damp hv.2)

theorem move_risk (l r c u : ℝ) :
    E.risk l r u ≤ 3 * (E.risk l r c +
      (ENNReal.ofReal ((u-c)^2) + ENNReal.ofReal ((u-c)^2))) := by
  refine (lintegral_mono (μ := μ) (E.move l r c u)).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_right _ (E.penalty_meas l r |u-c|),
    E.penalty_mean,sq_abs]
  exact le_rfl

assert_kernel_only move_risk
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
