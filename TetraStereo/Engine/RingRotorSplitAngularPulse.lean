import TetraStereo.Engine.RingRotorSplitAngularQuiet

/-! # Each switch contributes exactly one half to the limiting Rice integral -/
set_option autoImplicit false
noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Inverse Response.Clock
variable {K : ℕ → Curve} {L C : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {α l h z v δ : ℝ} {f : ℝ → ℝ}

open Spectral.Experiment (idealPace ideal_cont logistic_pace)

private theorem pace_upper {x y d : ℝ} (hy : y ∈ Icc (0:ℝ) 1)
    (hd : |x-y| ≤ d) :
    √(x*(1-x)) ≤ √(y*(1-y)) + √d := by
  have hh : (x-y)*(1-2*y) ≤ d := by
    have h := abs_le.mpr (show -1 ≤ 1-2*y ∧ 1-2*y ≤ 1 by
      constructor <;> linarith [hy.1,hy.2])
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans hd
  have hn := (abs_nonneg _).trans hd
  have hp := mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,sq_sqrt hn,sq_sqrt hp]
  nlinarith [sq_nonneg (x-y),mul_nonneg (sqrt_nonneg (y*(1-y))) (sqrt_nonneg d)]


theorem angular_error {F : Curve} {up : Bool} {c m ε : ℝ}
    (hk : Admissible F) (hs : Source F) (hc : Matches F up c m l (h+2) (ε^4))
    (he : 0 < ε) (hu : ε ≤ 1) (x : ℝ) (hx : x ∈ Icc l h) :
    |angular F x - idealPace c x| ≤ √(tolerance ε)/π := by
  have hh := (estimates hc hs he hu x hx).1
  have hy : logistic c x ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold logistic; positivity, div_le_self zero_le_one (by linarith [exp_pos (-2*(x-c))])⟩
  have ht := hk.slope_bounds x
  have hv : align up (slope F) x ∈ Icc (0:ℝ) 1 := by
    cases up <;> simp only [align,Bool.false_eq_true,↓reduceIte,mem_Icc] <;>
      constructor <;> linarith [ht.1,ht.2]
  have ha : align up (slope F) x*(1-align up (slope F) x) = slope F x*(1-slope F x) := by
    cases up <;> simp [align,mul_comm]
  rw [angular,← logistic_pace,← sub_div,abs_div,abs_of_pos pi_pos,← ha]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  have hu' := pace_upper hy hh
  rw [abs_sub_comm] at hh
  have hl' := pace_upper hv hh
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem ideal_length (ht : Tendsto L atTop atTop) (hl : l < z) (hh : z < h)
    (hc : Tendsto (fun n => C n/L n) atTop (𝓝 z)) :
    Tendsto (fun n => ∫ x in l*L n..h*L n, idealPace (C n) x) atTop (𝓝 (1/2)) := by
  obtain ⟨hx,hy⟩ := margins ht hl hh hc
  have hr := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
    (tendsto_exp_atTop.comp hy)
  have ht' : Tendsto (fun n => l*L n-C n) atTop atBot := by
    simpa only [Function.comp_def,neg_sub] using tendsto_neg_atTop_atBot.comp hx
  have hs := continuous_arctan.continuousAt.tendsto.comp (tendsto_exp_atBot.comp ht')
  have H := (hr.div_const π).sub (hs.div_const π)
  rw [arctan_zero,zero_div,sub_zero,show π/2/π = 1/2 by field_simp] at H
  refine H.congr fun n => ?_
  have hd (x : ℝ) :
      HasDerivAt (fun y => arctan (exp (y-C n)) / π) (idealPace (C n) x) x := by
    refine ((((hasDerivAt_id' x).sub_const (C n)).exp.arctan).div_const π).congr_deriv ?_
    unfold idealPace
    ring
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((ideal_cont (C n)).intervalIntegrable _ _)).symm

assert_kernel_only angular_error
assert_kernel_only ideal_length
end TetraStereo.Engine.RingSaddle.Profile.Block
