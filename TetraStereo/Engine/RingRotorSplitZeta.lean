import TetraStereo.KernelOnly
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cubic hyperbolic integral in the bias experiment

Expand the inverse square of sinh as a positive exponential series.
Each term integrates to a reciprocal cube. Summability of these integrals
justifies integration of the expansion on the entire positive half-line.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Zeta
open MeasureTheory Set

/-- The index starts at zero, so the exponential rate is twice n+1. -/
def term (n : ℕ) (x : ℝ) :=
  (8/3 : ℝ) * (n+1 : ℝ) * (x^3 * Real.exp (-(2*(n+1 : ℝ)*x)))

theorem series {x : ℝ} (hx : 0 < x) :
    HasSum (fun n => term n x) ((2/3 : ℝ)*x^3 / Real.sinh x ^ 2) := by
  let r := Real.exp (-2*x)
  have hr : 0 < r := Real.exp_pos _
  have ht : r < 1 := by
    unfold r
    rw [Real.exp_lt_one_iff]
    linarith
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr.le]
  have hsum : HasSum (fun n : ℕ => ((n:ℝ)+1)*r^n) (1 / (1-r)^2) := by
    simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm
  have hs : 0 < Real.sinh x := by
    rw [Real.sinh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)
  have hr' : r = Real.exp (-x) ^ 2 := by
    rw [sq, ← Real.exp_add]
    unfold r
    congr 1
    ring
  have hid : (1-r)^2 = 4*r*Real.sinh x^2 := by
    have h : 1-r = 2*Real.exp (-x)*Real.sinh x := by
      have he : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
      rw [Real.sinh_eq,hr']
      linarith only [he]
    rw [h,hr']
    ring
  convert hsum.mul_left ((8/3 : ℝ)*x^3*r) using 1
  · funext n
    have he : Real.exp (-(2*(n+1 : ℝ)*x)) = r*r^n := by
      unfold r
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [term,he]
    ring
  · rw [hid]
    field_simp
    ring

theorem integral_term (n : ℕ) :
    (∫ x : ℝ in Ioi 0, term n x) = 1 / ((n:ℝ)+1)^3 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<4)
    (by positivity : (0:ℝ)<2*((n:ℝ)+1))
  have hp (t : ℝ) : t ^ ((4:ℝ)-1) = t^3 := by
    rw [show (4:ℝ)-1 = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hq (t : ℝ) : t ^ (4:ℝ) = t^4 := by
    simp
  simp only [hp,hq] at h
  unfold term
  rw [integral_const_mul,h]
  norm_num [Nat.factorial]
  field_simp
  ring

theorem integrable_term (n : ℕ) : IntegrableOn (term n) (Ioi 0) := by
  by_contra h
  have hz := integral_undef h
  rw [integral_term] at hz
  exact (show 0 < 1 / ((n:ℝ)+1)^3 by positivity).ne' hz

theorem summable_cubes : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^3) := by
  simpa using (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))

theorem summable_integral_norm :
    Summable (fun n => ∫ x : ℝ in Ioi 0, ‖term n x‖) := by
  apply summable_cubes.congr
  intro n
  rw [← integral_term]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  exact (Real.norm_of_nonneg (by unfold term; positivity)).symm

theorem sinh_zeta :
    (∫ x : ℝ in Ioi 0, (2/3 : ℝ)*x^3 / Real.sinh x ^ 2) =
      ∑' n : ℕ, (1:ℝ) / ((n:ℝ)+1)^3 := by
  have h := integral_tsum_of_summable_integral_norm integrable_term summable_integral_norm
  simp only [integral_term] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  exact (series hx).tsum_eq.symm

theorem integrable_sinh_zeta :
    IntegrableOn (fun x : ℝ => (2/3 : ℝ)*x^3 / Real.sinh x ^ 2) (Ioi 0) := by
  by_contra h
  have hz := integral_undef h
  rw [sinh_zeta] at hz
  have hp := summable_cubes.le_tsum 0 (fun _ _ => by positivity)
  rw [hz] at hp
  norm_num at hp

assert_kernel_only series
assert_kernel_only integral_term
assert_kernel_only integrable_term
assert_kernel_only summable_cubes
assert_kernel_only summable_integral_norm
assert_kernel_only sinh_zeta
assert_kernel_only integrable_sinh_zeta

end TetraStereo.Engine.RingSaddle.Zeta
end
