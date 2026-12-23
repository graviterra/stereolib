import TetraStereo.Engine.RingRotorSplitMatrixCurveLaw

/-! # A pointwise slope tolerance controls the entire angular integral -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (Matches align slope logistic)
open TetraStereo.Engine.RingSaddle.Profile.Block (angular)
open Experiment (idealPace logistic_pace ideal_integral ideal_cont)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (E : ScoreCurve μ)
  {l r c m ε τ : ℝ} {up : Bool}

theorem speed_lipschitz {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (h : |x-y| ≤ τ) : √(x*(1-x)) ≤ √(y*(1-y)) + √τ := by
  have hu : |1-x-y| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hx.2,hy.2],by linarith [hx.1,hy.1]⟩
  have hv : |x*(1-x)-y*(1-y)| ≤ τ := by
    rw [show x*(1-x)-y*(1-y) = (x-y)*(1-x-y) by ring, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans h
  have ht := (abs_nonneg _).trans h
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [add_sq,sq_sqrt ht,sq_sqrt (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))]
  linarith only [(abs_le.mp hv).2,show 0 ≤ 2 * √(y*(1-y)) * √τ by positivity]

theorem pace_tolerance (h : l < r)
    (ht : ∀ x ∈ Icc l r, |align up (Profile.slope E.K) x - logistic c x| ≤ τ) :
    (∫ t in l..r, E.pace t) ≤ 1/2 + (r-l)*(√τ/π) := by
  have hv := (ideal_cont c).intervalIntegrable l r (μ := volume)
  have hi : IntervalIntegrable (fun _ => √τ/π) volume l r := intervalIntegrable_const
  have hp (x : ℝ) (hx : x ∈ Icc l r) : E.pace x ≤ idealPace c x + √τ/π := by
    have hs := E.good.slope_bounds x
    have hu : align up (Profile.slope E.K) x ∈ Icc (0:ℝ) 1 := by
      cases up <;> simp only [align,Bool.false_eq_true,↓reduceIte,mem_Icc] <;>
        constructor <;> linarith [hs.1,hs.2]
    have hy : logistic c x ∈ Icc (0:ℝ) 1 :=
      ⟨by unfold logistic; positivity, div_le_self zero_le_one (by linarith [exp_pos (-2*(x-c))])⟩
    have he : align up (Profile.slope E.K) x*(1-align up (Profile.slope E.K) x) = Profile.slope E.K x*(1-Profile.slope E.K x) := by
      cases up <;> simp [align,mul_comm]
    rw [pace,angular,← he,← logistic_pace,← add_div]
    exact div_le_div_of_nonneg_right (speed_lipschitz hu hy (ht x hx)) pi_pos.le
  have hb := intervalIntegral.integral_mono_on h.le
    (E.pace_cont.intervalIntegrable l r) (hv.add hi) hp
  rw [intervalIntegral.integral_add hv hi,intervalIntegral.integral_const,smul_eq_mul] at hb
  exact hb.trans (add_le_add_left (ideal_integral c) _)

assert_kernel_only pace_tolerance
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
