import TetraStereo.Engine.RingRotorSplitArcExcess
import TetraStereo.Engine.RingRotorSplitArcRotation

/-! # Bounding the Rice integral directly from a switch certificate -/
set_option autoImplicit false
noncomputable section
open Real Set Filter
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Spectral
open Profile
open TetraStereo.Engine.RingSaddle.Profile (model energy Matches)

open TetraStereo.Engine.RingSaddle.Profile (logistic align slope estimates tolerance Source)
open MeasureTheory
namespace Experiment

def idealPace (c x : ℝ) := (exp (x-c)/(1+exp (x-c)^2))/π

theorem ideal_cont (c : ℝ) : Continuous (idealPace c) := by
  have hc : Continuous (fun x => exp (x-c)) := by fun_prop
  exact (hc.div (continuous_const.add (hc.pow 2)) (fun x => by dsimp; positivity)).div_const π

theorem ideal_integral {l r : ℝ} (c : ℝ) :
    (∫ x in l..r, idealPace c x) ≤ 1/2 := by
  have hd (x : ℝ) :
      HasDerivAt (fun y => arctan (exp (y-c)) / π) (idealPace c x) x := by
    refine ((((hasDerivAt_id' x).sub_const c).exp.arctan).div_const π).congr_deriv ?_
    unfold idealPace
    ring
  have hh : Continuous (idealPace c) := ideal_cont c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hh.intervalIntegrable l r),← sub_div,div_le_iff₀ pi_pos]
  linarith [arctan_lt_pi_div_two (exp (r-c)), arctan_nonneg.mpr (exp_pos (l-c)).le]

private theorem sqrt_error {x y d : ℝ} (hy : y ∈ Icc (0:ℝ) 1)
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

theorem logistic_pace (c x : ℝ) :
    √(logistic c x*(1-logistic c x))/π = idealPace c x := by
  have ha := exp_pos (x-c)
  have hh : 1+exp (x-c)^2 ≠ 0 := by positivity
  have he : logistic c x = exp (x-c)^2/(1+exp (x-c)^2) := by
    rw [logistic,neg_mul,exp_neg,two_mul,exp_add,← sq]
    field_simp
    ring
  have hm : logistic c x*(1-logistic c x) = (exp (x-c)/(1+exp (x-c)^2))^2 := by
    rw [he]
    field_simp
    ring
  rw [hm,sqrt_sq (by positivity)]
  rfl

variable {ι : Type} [Fintype ι] (E : Experiment ι)
variable {K : Inverse.Curve} {up : Bool} {c m l r ε : ℝ}

theorem pace_estimate (hi : ∀ z, E.info z = K (exp (-2*z)))
    (hk : Source K) (hc : Matches K up c m l (r+2) (ε^4))
    (he : 0 < ε) (hu : ε ≤ 1) (x : ℝ) (hx : x ∈ Icc l r) :
    E.pace x ≤ idealPace c x + √(tolerance ε)/π := by
  have hs : TetraStereo.Engine.RingSaddle.Profile.slope K x = E.response x := by
    have hh := (E.log_info_deriv x).deriv
    simp_rw [hi] at hh
    exact hh
  have hh := (estimates hc hk he hu x hx).1
  have hy : logistic c x ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold logistic; positivity, div_le_self zero_le_one (by linarith [exp_pos (-2*(x-c))])⟩
  have hp := sqrt_error hy hh
  have ha : align up (TetraStereo.Engine.RingSaddle.Profile.slope K) x*(1-align up (TetraStereo.Engine.RingSaddle.Profile.slope K) x) = E.response x*(1-E.response x) := by
    cases up <;> simp [align,hs,mul_comm]
  rw [ha] at hp
  rw [pace,← logistic_pace,← add_div]
  exact div_le_div_of_nonneg_right hp pi_pos.le

assert_kernel_only ideal_integral
assert_kernel_only pace_estimate
end Experiment
end TetraStereo.Engine.RingSaddle.Spectral
