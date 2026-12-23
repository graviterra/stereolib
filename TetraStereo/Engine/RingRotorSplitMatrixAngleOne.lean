import TetraStereo.Engine.RingRotorSplitMatrixAngleFitted

/-! # Exact slope and mean crossing count on a one-step molecular clock -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Spectral
open Launch (stream bath Bath Record normal)
open Launch.FiniteShift (standard)
open Inverse (Pair infoAt record info_pos record_pos segment segment_record)
open TetraStereo.Engine.RingSaddle.Profile (energy Admissible)
open TetraStereo.Engine.RingSaddle.Profile.Block (clock tail covers regular)

variable {a : ℝ} (ha : 0 < a) (S : ℕ → ℝ) {N : Option ℕ} (hn : covers 1 N)
variable {s t d : ℝ}

open TetraStereo.Engine.RingSaddle.Profile (model model_slope logistic oriented)
open Spectral.Experiment (idealPace ideal_cont logistic_pace)

theorem single : covers 1 (some 1) := by
  intro m hm
  cases hm
  exact le_rfl

theorem single_shape :
    Profile.slope (tail ha S 0 (some 1)) = fun x => 1-logistic 0 x := by
  let c := (exp (S 1-S 0)+a)^2
  have hc : 0 < c := by unfold c; positivity
  have he : energy (tail ha S 0 (some 1)) =
      fun x => log c/2 + energy (model false 0) x := by
    funext x
    have hi : tail ha S 0 (some 1) (exp (-2*x)) = c * model false 0 (exp (-2*x)) := by
      simp [tail,Inverse.window,Inverse.add,clock,Bridge.step,model,c,div_eq_mul_inv]
    rw [energy,hi,log_mul hc.ne' (Profile.model_pos false 0 _ (exp_pos _)).ne',add_div]
    rfl
  unfold Profile.slope
  rw [he,deriv_const_add']
  exact model_slope false 0

theorem single_speed (x : ℝ) :
    (actual ha S single).pace x = idealPace 0 x := by
  change √(Profile.slope (tail ha S 0 (some 1)) x *
    (1-Profile.slope (tail ha S 0 (some 1)) x))/π = _
  rw [single_shape,sub_sub_cancel,mul_comm,logistic_pace]

theorem single_mean (u : ℝ) (h : s < t) :
    expectedHits ha S single u s t = (arctan (exp t)-arctan (exp s))/π := by
  rw [expectedHits_eq ha S single u h]
  simp_rw [single_speed]
  have hd (x : ℝ) :
      HasDerivAt (fun y => arctan (exp y)/π) (idealPace 0 x) x := by
    refine (((hasDerivAt_id' x).exp.arctan).div_const π).congr_deriv ?_
    simp only [idealPace,sub_zero]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((ideal_cont _).intervalIntegrable _ _),sub_div]

assert_kernel_only single_shape
assert_kernel_only single_mean
end TetraStereo.Engine.RingSaddle.Vary.Anchor
