import TetraStereo.Engine.RingRotorSplitProfileNewBlockCover
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrated switch counts on individual windows

Both variation and the integrated response product count a logistic
transition up to endpoint losses and a uniform comparison error.
On a plateau the integral error has no interval length factor.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse
namespace Block
open MeasureTheory

variable {K : Curve} {a b m c ε : ℝ} {up : Bool}

def signal (variation : Bool) (K : Curve) (x : ℝ) :=
  if variation then |deriv (slope K) x| else 2*slope K x*(1-slope K x)

theorem continuous_signal (hk : Admissible K) (v : Bool) : Continuous (signal v K) := by
  have hd : Continuous (slope K) :=
    continuous_iff_continuousAt.mpr fun x => (hk.analytic_slope x).continuousAt
  have he : Continuous (deriv (slope K)) :=
    continuous_iff_continuousAt.mpr fun x => (hk.analytic_slope x).deriv.continuousAt
  cases v
  · exact (continuous_const.mul hd).mul (continuous_const.sub hd)
  · exact he.abs

private theorem signal_error (hm : Matches K up c m a (b+2) (ε^4)) (hk : Admissible K)
    (hs : Source K) (he : 0 < ε) (he' : ε ≤ 1)
    (v : Bool) (x : ℝ) (hx : x ∈ Icc a b) :
    |signal v K x - deriv (logistic c) x| ≤ 2*tolerance ε := by
  obtain ⟨hf,hg⟩ := estimates hm hs he he' x hx
  have hp : 0 < logistic c x := by unfold logistic; positivity
  have hu : logistic c x ≤ 1 := div_le_self zero_le_one (le_add_of_nonneg_right (exp_pos _).le)
  cases v
  · have hv := hk.slope_bounds x
    have hd : align up (slope K) x ∈ Icc 0 1 := by
      cases up
      · exact ⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩
      · exact hv
    have hr : |1-align up (slope K) x-logistic c x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hd.2],by linarith [hd.1]⟩
    have h : signal false K x - deriv (logistic c) x =
        2 * (align up (slope K) x - logistic c x) * (1-align up (slope K) x-logistic c x) := by
      rw [(logistic_diff c x).deriv]
      cases up <;> simp only [signal,align,Bool.false_eq_true,if_false,if_true] <;> ring
    rw [h,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_of_le_one_right (by positivity) hr).trans
      (mul_le_mul_of_nonneg_left hf (by norm_num))
  · have hpos : 0 ≤ deriv (logistic c) x := by
      rw [(logistic_diff c x).deriv]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hu)
    have h : signal true K x = |deriv (align up (slope K)) x| := by
      rw [align_diff (hk.analytic_slope x).differentiableAt]
      cases up <;> simp [signal]
    rw [h,← abs_of_nonneg hpos]
    exact (abs_abs_sub_abs_le _ _).trans
      (hg.trans (by linarith [(abs_nonneg _).trans hg]))

theorem counts (hm : Matches K up c m a (b+2) (ε^4)) (hk : Admissible K)
    (hs : Source K) (he : 0 < ε) (he' : ε ≤ 1)
    (v : Bool) (hab : a ≤ b) :
    |(∫ x in a..b, signal v K x) - (logistic c b-logistic c a)| ≤
      2*tolerance ε*(b-a) := by
  have hd : Continuous (deriv (logistic c)) := by
    rw [show deriv (logistic c) = fun x => 2*logistic c x*(1-logistic c x) from
      funext (fun x => (logistic_diff c x).deriv)]
    have hc : Continuous (logistic c) :=
      continuous_iff_continuousAt.mpr fun x => (logistic_diff c x).continuousAt
    exact (continuous_const.mul hc).mul (continuous_const.sub hc)
  have hi := hd.intervalIntegrable a b (μ := volume)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (logistic_diff c x).differentiableAt.hasDerivAt) hi
  rw [← heq,← intervalIntegral.integral_sub
    ((continuous_signal hk v).intervalIntegrable a b) hi,← Real.norm_eq_abs,
    ← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hab]
  intro x hx
  rw [Real.norm_eq_abs]
  exact signal_error hm hk hs he he' v x (Ioc_subset_Icc_self hx)

private theorem comparison (hk : Admissible K) (high v : Bool) (x : ℝ) :
    0 ≤ signal v K x ∧ signal v K x ≤
      2*(if high then 1-slope K x else slope K x) := by
  have hd := hk.slope_bounds x
  have hp := hd.1
  have hn := sub_nonneg.mpr hd.2
  have he : 0 ≤ signal v K x ∧ signal v K x ≤ 2*slope K x*(1-slope K x) := by
    cases v
    · exact ⟨by simp only [signal,Bool.false_eq_true,if_false]; positivity,le_rfl⟩
    · exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [(hk.speed x).1],(hk.speed x).2⟩⟩
  refine ⟨he.1,he.2.trans ?_⟩
  cases high
  · exact mul_le_of_le_one_right (by positivity) (sub_le_self _ hp)
  · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hd.2) hn

theorem quiet_counts {S : ℕ → ℝ} {N : Option ℕ} {u n : ℕ} {l h : ℝ}
    (high v : Bool) (ha : 0 < a) (hS : S 0 = 0) (hu : 0 < u)
    (hun : u < n) (hn : covers n N) (hlh : l ≤ h) :
    |∫ x in l..h, signal v (tail ha S 0 N) x| ≤ 2*quiet high a S u n l h := by
  let F := tail ha S 0 N
  have hk : Admissible F := (regular ha S (hn.mono (by omega))).2
  have hd : Continuous (slope F) :=
    continuous_iff_continuousAt.mpr fun x => (hk.analytic_slope x).continuousAt
  have hi := hd.intervalIntegrable l h (μ := volume)
  have hd' (x : ℝ) : HasDerivAt (energy F) (slope F x) x :=
    (energy_analytic hk.analytic hk.positive x).differentiableAt.hasDerivAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd' x) hi
  have hx := abs_le.mp (steady_log high ha hS hu hun hn
    (show l ∈ Icc l h from ⟨le_rfl,hlh⟩))
  have hy := abs_le.mp (steady_log high ha hS hu hun hn
    (show h ∈ Icc l h from ⟨hlh,le_rfl⟩))
  have hc : Continuous (fun x => 2*(if high then 1-slope F x else slope F x)) := by
    cases high
    · exact continuous_const.mul hd
    · exact continuous_const.mul (continuous_const.sub hd)
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg hlh
    (fun x _ => (comparison hk high v x).1))]
  refine (intervalIntegral.integral_mono_on hlh
    ((continuous_signal hk v).intervalIntegrable l h) (hc.intervalIntegrable l h)
    (fun x _ => (comparison hk high v x).2)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  cases high
  · simp only [Bool.false_eq_true,if_false] at hx hy ⊢
    rw [he]
    unfold F
    linarith
  · simp only [if_true] at hx hy ⊢
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi,he,
      intervalIntegral.integral_const,smul_eq_mul]
    unfold F
    linarith

assert_kernel_only quiet_counts
assert_kernel_only counts
end Block
end TetraStereo.Engine.RingSaddle.Profile
end
