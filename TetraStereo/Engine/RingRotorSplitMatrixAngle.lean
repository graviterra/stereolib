import TetraStereo.Engine.RingRotorSplitMatrixLine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Cubic tracking and fourth-order loss estimates for a single turn -/
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn

variable {ρ q : ℝ} {δ : ℕ → ℝ}

def bend (ρ x : ℝ) := arctan (ρ * tan x)

def factor (ρ x : ℝ) := 1-(1-ρ^2)*sin x^2

lemma tan_bound {x : ℝ} (hp : 0 ≤ x) (hx : x ≤ 1/2) :
    x ≤ tan x ∧ tan x ≤ x + x^3 := by
  have hc : 1 - x^2/2 ≤ cos x := one_sub_sq_div_two_le_cos
  have hh : x^2 ≤ 1 := by nlinarith
  refine ⟨le_tan hp (by linarith [two_le_pi]),?_⟩
  rw [tan_eq_sin_div_cos,div_le_iff₀ (by linarith : 0 < cos x)]
  have hs := le_of_abs_le (abs_sin_le_abs (x := x))
  rw [abs_of_nonneg hp] at hs
  refine hs.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity)))
  nlinarith [mul_nonneg (pow_nonneg hp 3) (sub_nonneg.mpr hh)]

lemma bend_bound (hp : 0 < ρ) (hr : ρ < 1) {x : ℝ} (hx : |x| ≤ 1/2) :
    |bend ρ x - ρ*x| ≤ |x|^3 := by
  wlog h : 0 ≤ x
  · have he := this hp hr (x := -x) (by rwa [abs_neg]) (by linarith)
    rw [bend,tan_neg,mul_neg,arctan_neg,mul_neg,neg_sub_neg,abs_sub_comm,abs_neg] at he
    exact he
  rw [abs_of_nonneg h] at hx ⊢
  obtain ⟨ht,hu⟩ := tan_bound h hx
  have hz : 0 ≤ bend ρ x := arctan_nonneg.mpr (mul_nonneg hp.le (h.trans ht))
  have hy : bend ρ x ≤ x := by
    have ha : ρ * tan x ≤ tan x := mul_le_of_le_one_left (h.trans ht) hr.le
    exact (arctan_mono ha).trans_eq (arctan_tan (by linarith [two_le_pi])
      (by linarith [two_le_pi]))
  obtain ⟨hb,hc⟩ := tan_bound hz (hy.trans hx)
  rw [show tan (bend ρ x) = ρ * tan x from tan_arctan _] at hb hc
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_left ht hp.le,pow_le_pow_left₀ hz hy 3]
  · nlinarith [mul_le_mul_of_nonneg_left hu hp.le,
      mul_le_of_le_one_left (pow_nonneg h 3) hr.le]

lemma sin_gap {x : ℝ} (hx : |x| ≤ 1/2) : x^2 - sin x^2 ≤ x^4 := by
  wlog h : 0 ≤ x
  · simpa only [sin_neg,neg_sq,show (-x)^4 = x^4 by ring] using
      this (x := -x) (by rwa [abs_neg]) (by linarith)
  rw [abs_of_nonneg h] at hx
  have hc : 1-x^2/2 ≤ cos x := one_sub_sq_div_two_le_cos
  have hs : x*cos x ≤ sin x := by
    have ht := (tan_bound h hx).1
    rwa [tan_eq_sin_div_cos,le_div_iff₀ (by nlinarith : 0 < cos x)] at ht
  have hl := (mul_le_mul_of_nonneg_left hc h).trans hs
  have hn : 0 ≤ x * (1-x^2/2) := mul_nonneg h (by nlinarith)
  nlinarith [pow_le_pow_left₀ hn hl 2,pow_nonneg h 6]

lemma log_gap {u : ℝ} (hv : u ≤ 1/2) :
    |log (1-u)+u| ≤ 2*u^2 := by
  have hh : 0 < 1-u := by linarith
  have he : (1-u)⁻¹ ≤ 1+u+2*u^2 := by
    rw [inv_le_iff_one_le_mul₀ hh]
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-2*u by linarith)]
  exact abs_le.mpr ⟨by linarith [one_sub_inv_le_log_of_pos hh],
    by nlinarith [log_le_sub_one_of_pos hh]⟩

lemma factor_gap (hp : 0 < ρ) (hr : ρ < 1) {x : ℝ} (hx : |x| ≤ 1/2) :
    |log (factor ρ x)+(1-ρ^2)*x^2| ≤ 3*|x|^4 := by
  have h : 0 ≤ 1-ρ^2 := by nlinarith
  have hu := mul_nonneg h (sq_nonneg (sin x))
  have hv : (1-ρ^2)*sin x^2 ≤ x^2 :=
    (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)).trans sin_sq_le_sq
  have hs := log_gap (by nlinarith [sq_abs x,abs_nonneg x] : (1-ρ^2)*sin x^2 ≤ 1/2)
  have hd := mul_le_of_le_one_left
    (sub_nonneg.mpr (sin_sq_le_sq (x := x))) (sub_le_self 1 (sq_nonneg ρ))
  rw [factor,show |x|^4 = x^4 by rw [show (4 : ℕ) = 2*2 by rfl,pow_mul,pow_mul,sq_abs]]
  have hl := pow_le_pow_left₀ hu hv 2
  have hm := mul_le_mul_of_nonneg_left (sin_sq_le_sq (x := x)) h
  rcases abs_le.mp hs with ⟨h₁,h₂⟩
  apply abs_le.mpr
  constructor <;> nlinarith [sin_gap hx,sq_nonneg (x^2)]

assert_kernel_only bend_bound
assert_kernel_only factor_gap
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn
