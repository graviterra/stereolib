import TetraStereo.Engine.RingRotorSplitSpectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Sharp angle bound and local switch geometry

For the standardized Gaussian estimator with common random numbers the
angle divided by π equals the probability of different endpoint signs.
The deterministic bound below uses only the coefficient vectors.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Spectral

open Real

namespace Experiment
variable {ι : Type*} [Fintype ι] (E : Experiment ι)

theorem velocity_share (s : ℝ) :
    (∑ i, E.velocity i s ^ 2) = 1 - E.response s := by
  have h := E.unit_norm s
  rw [Finset.sum_add_distrib, E.displacement_share] at h
  exact eq_sub_of_add_eq h

/-- Apply Cauchy–Schwarz separately to the two independent innovation blocks. -/
theorem covariance_upper (s t : ℝ) :
    E.covariance s t ≤
      √(1 - E.response s) * √(1 - E.response t) + √(E.response s) * √(E.response t) := by
  unfold covariance
  rw [Finset.sum_add_distrib, ← E.velocity_share, ← E.velocity_share,
    ← E.displacement_share, ← E.displacement_share]
  exact add_le_add
    (Real.sum_mul_le_sqrt_mul_sqrt _ (fun i => E.velocity i s) (fun i => E.velocity i t))
    (Real.sum_mul_le_sqrt_mul_sqrt _ (fun i => E.displacement i s) (fun i => E.displacement i t))

/-- A complete passage forces a turn of the standardized score. This
bound controls the probability of opposite endpoint signs directly. -/
theorem passage_angle {s t d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (h : (E.response s = d ∧ E.response t = 1 - d) ∨
         (E.response s = 1 - d ∧ E.response t = d)) :
    π / 2 - 2 * arcsin (√d) ≤ arccos (E.covariance s t) := by
  by_cases hθ : 0 ≤ π / 2 - 2 * arcsin (√d)
  · have hθ' : π / 2 - 2 * arcsin (√d) ≤ π := by
      linarith only [Real.pi_pos, Real.arcsin_nonneg.mpr (Real.sqrt_nonneg d)]
    apply le_trans (Real.arccos_cos hθ hθ').symm.le
    apply Real.antitone_arccos
    rw [Real.cos_pi_div_two_sub, Real.sin_two_mul,
      Real.sin_arcsin (by linarith only [Real.sqrt_nonneg d] : -1 ≤ √d)
        (Real.sqrt_le_one.mpr hd'), Real.cos_arcsin, Real.sq_sqrt hd]
    apply le_trans (E.covariance_upper s t)
    rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [ht, hs, sub_sub_cancel] <;>
      exact le_of_eq (by ring)
  · exact (le_of_not_ge hθ).trans (Real.arccos_nonneg _)

theorem passage_bound {s t d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (h : (E.response s = d ∧ E.response t = 1 - d) ∨
         (E.response s = 1 - d ∧ E.response t = d)) :
    1 / 2 - 2 * arcsin (√d) / π ≤ arccos (E.covariance s t) / π := by
  rw [le_div_iff₀ Real.pi_pos]
  apply le_trans _ (E.passage_angle hd hd' h)
  have hπ := Real.pi_pos
  exact le_of_eq (by field_simp)

assert_kernel_only velocity_share
assert_kernel_only covariance_upper
assert_kernel_only passage_angle
assert_kernel_only passage_bound

end Experiment

namespace Experiment
variable {ι : Type*} [Fintype ι] (E : Experiment ι)

/-- Angular coordinate of the relative strengths of the two blocks. -/
def angle (s : ℝ) := arcsin (√(E.response s))

theorem angle_deriv (s : ℝ) :
    HasDerivAt E.angle
      (deriv E.response s / (2 * √(E.response s * (1 - E.response s)))) s := by
  have hf : E.angle = fun x => arctan (√(E.response x / (1 - E.response x))) := by
    funext x
    obtain ⟨h, h'⟩ := E.strict_bounds x
    have h₁ : -1 < √(E.response x) := by linarith only [Real.sqrt_nonneg (E.response x)]
    have h₂ : √(E.response x) < 1 := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt h.le h'
    unfold angle
    rw [Real.arcsin_eq_arctan ⟨h₁, h₂⟩, Real.sq_sqrt h.le, Real.sqrt_div h.le]
  rw [hf]
  obtain ⟨h, h'⟩ := E.strict_bounds s
  have g := sub_pos.mpr h'
  have g' := div_pos h g
  have hc := (E.response_deriv s).differentiableAt.hasDerivAt
  have hr : HasDerivAt (fun x => E.response x / (1 - E.response x))
      (deriv E.response s / (1 - E.response s)^2) s := by
    refine (hc.fun_div (hc.const_sub 1) g.ne').congr_deriv ?_
    ring
  refine ((hr.sqrt g'.ne').arctan).congr_deriv ?_
  have hden : 1 + E.response s / (1 - E.response s) = 1 / (1 - E.response s) := by
    field_simp
    ring
  rw [Real.sq_sqrt g'.le, hden, Real.sqrt_div h.le, Real.sqrt_mul h.le]
  have hs := Real.sqrt_pos.mpr h
  have hg := Real.sqrt_pos.mpr g
  field_simp
  ring_nf
  rw [Real.sq_sqrt g.le]
  ring

/-- Pointwise bound whose integral is the finite passage cost in the
Gaussian crossing formula, before division by π. -/
theorem angle_speed (s : ℝ) :
    |deriv E.angle s| ≤ √(E.response s * (1 - E.response s)) := by
  obtain ⟨h, h'⟩ := E.strict_bounds s
  have g := mul_pos h (sub_pos.mpr h')
  have den := mul_pos (show (0 : ℝ) < 2 by norm_num) (Real.sqrt_pos.mpr g)
  rw [(E.angle_deriv s).deriv, abs_div, abs_of_pos den, div_le_iff₀ den]
  have a := E.speed s
  rw [abs_le]
  constructor <;> nlinarith only [a.1, a.2, Real.sq_sqrt g.le]

assert_kernel_only angle_deriv
assert_kernel_only angle_speed
end Experiment

namespace Profile

/-- The two local information models at a switch, divided by the
velocity cost and centered at equal costs. -/
def rise (x : ℝ) := 1 + Real.exp x ^ 2
def fall (x : ℝ) := Real.exp x ^ 2 / rise x

theorem rise_pos (x : ℝ) : 0 < rise x := by unfold rise; positivity

theorem rise_deriv (x : ℝ) : HasDerivAt rise (2 * Real.exp x ^ 2) x := by
  have he := Real.hasDerivAt_exp x
  unfold rise
  simp_rw [sq]
  exact ((he.fun_mul he).const_add 1).congr_deriv (by ring)

theorem fall_deriv (x : ℝ) : HasDerivAt fall (2 * fall x * (1 - fall x)) x := by
  have h := rise_pos x
  have he := Real.hasDerivAt_exp x
  have hh : HasDerivAt (fun y => Real.exp y ^ 2) (2 * Real.exp x ^ 2) x := by
    simp_rw [sq]
    exact (he.fun_mul he).congr_deriv (by ring)
  refine (hh.fun_div (rise_deriv x) h.ne').congr_deriv ?_
  unfold fall
  field_simp

theorem rise_response (x : ℝ) :
    HasDerivAt (fun y => Real.log (rise y) / 2) (fall x) x := by
  refine (((rise_deriv x).log (rise_pos x).ne').div_const 2).congr_deriv ?_
  unfold fall
  ring

theorem fall_response (x : ℝ) :
    HasDerivAt (fun y => Real.log (fall y) / 2) (1 - fall x) x := by
  have h : 0 < fall x := div_pos (by positivity) (rise_pos x)
  refine (((fall_deriv x).log h.ne').div_const 2).congr_deriv ?_
  field_simp

theorem halving_at_switch :
    rise (Real.log 2) / rise 0 = 5 / 2 ∧ fall (Real.log 2) / fall 0 = 8 / 5 := by
  unfold fall rise
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_zero]
  norm_num

def rotation (a b x : ℝ) := (a + Real.exp x * b) / √(rise x)

/-- In the limiting local model two nonzero anchor scores of opposite
sign give a unique crossing at a log ratio. -/
theorem crossing {a b : ℝ} (hb : b ≠ 0) (h : a / b < 0) (x : ℝ) :
    rotation a b x = 0 ↔ x = Real.log |a / b| := by
  have hd := Real.sqrt_pos.mpr (rise_pos x)
  unfold rotation
  rw [div_eq_zero_iff, or_iff_left hd.ne', abs_of_neg h,
      ← @Real.exp_eq_exp x _, Real.exp_log (neg_pos.mpr h), ← neg_div, eq_div_iff hb]
  constructor <;> intro he <;> linarith only [he]

theorem no_crossing {a b : ℝ} (hb : b ≠ 0) (h : 0 ≤ a / b) (x : ℝ) :
    rotation a b x ≠ 0 := by
  have hd := Real.sqrt_pos.mpr (rise_pos x)
  unfold rotation
  intro hz
  rw [div_eq_zero_iff, or_iff_left hd.ne'] at hz
  have he : Real.exp x = -(a / b) := by
    rw [← neg_div, eq_div_iff hb]
    linarith only [hz]
  linarith only [Real.exp_pos x, he, h]

assert_kernel_only rise_response
assert_kernel_only fall_response
assert_kernel_only fall_deriv
assert_kernel_only halving_at_switch
assert_kernel_only crossing
assert_kernel_only no_crossing
end Profile

namespace Profile

/-- The expression from the shared-noise covariance identity, evaluated
at the two local models. The rising and falling costs produce exactly
the same kernel of the normalized two-anchor rotation. -/
def kernel (J : ℝ → ℝ) (x y : ℝ) :=
  (amplitude x * J x + amplitude y * J y) /
    ((amplitude x + amplitude y) * √(J x * J y))

def rotationKernel (x y : ℝ) := (1 + exp x * exp y) / (√(rise x) * √(rise y))

theorem rise_kernel (x y : ℝ) : kernel rise x y = rotationKernel x y := by
  have hx := rise_pos x
  have hy := rise_pos y
  have sx := Real.sqrt_pos.mpr hx
  have sy := Real.sqrt_pos.mpr hy
  have hu := Real.exp_pos x
  have hv := Real.exp_pos y
  unfold kernel rotationKernel amplitude
  rw [Real.sqrt_mul hx.le, Real.exp_neg, Real.exp_neg]
  have h : 0 < (exp x)⁻¹ + (exp y)⁻¹ := by positivity
  field_simp
  unfold rise
  ring

theorem fall_kernel (x y : ℝ) : kernel fall x y = rotationKernel x y := by
  have hx := rise_pos x
  have hy := rise_pos y
  have sx := Real.sqrt_pos.mpr hx
  have sy := Real.sqrt_pos.mpr hy
  have hu := Real.exp_pos x
  have hv := Real.exp_pos y
  have hf : 0 < fall x := div_pos (by positivity) hx
  unfold kernel rotationKernel amplitude
  rw [Real.sqrt_mul hf.le, Real.exp_neg, Real.exp_neg]
  unfold fall
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq hu.le, Real.sqrt_sq hv.le]
  have h : 0 < (exp x)⁻¹ + (exp y)⁻¹ := by positivity
  field_simp
  simp only [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  unfold rise
  ring

theorem rotation_covariance (x y : ℝ) :
    rotation 1 0 x * rotation 1 0 y + rotation 0 1 x * rotation 0 1 y =
      rotationKernel x y := by
  unfold rotation rotationKernel
  simp only [mul_zero, add_zero, mul_one, zero_add, div_eq_mul_inv, mul_inv_rev]
  ring

assert_kernel_only rise_kernel
assert_kernel_only fall_kernel
assert_kernel_only rotation_covariance
end Profile
end TetraStereo.Engine.RingSaddle.Spectral
