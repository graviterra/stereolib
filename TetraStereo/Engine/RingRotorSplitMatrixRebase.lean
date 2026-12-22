import TetraStereo.Engine.RingRotorSplitMatrixRadialGap

/-! # Dilation of weighted square-root distance and discarded mass -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp

variable (P : Cusp)


def flank (h x : ℝ) := wing (x/h) * P.root 1 x
def middle (h x : ℝ) := P.shape 1 x - P.flank h x ^ 2

variable {h : ℝ} (hh : 0 < h)
include hh

theorem rebase {f F : ℝ → ℝ} {K : ℝ} (hf : ∀ x, f (h*x) = (h^P.κ/h) * F x)
    (hi : Integrable F ∧ (∫ x, F x) ≤ K) :
    Integrable f ∧ (∫ x, f x) ≤ h^P.κ * K := by
  constructor
  · rw [← integrable_comp_mul_left_iff f hh.ne']
    exact (hi.1.const_mul (h^P.κ/h)).congr (Eventually.of_forall fun x => (hf x).symm)
  have he := Measure.integral_comp_mul_left f h
  simp only [hf,integral_const_mul,abs_of_pos (inv_pos.mpr hh),smul_eq_mul] at he
  have hu := mul_le_mul_of_nonneg_left hi.2 (rpow_pos_of_pos hh P.κ).le
  field_simp at he
  linarith

lemma root_scale (x : ℝ) : P.root 1 (h*x) = √(h^P.κ/h) * P.root h x := by
  rw [root,P.scale hh,sqrt_mul (by positivity),root]

lemma flank_scale (x : ℝ) : P.flank h (h*x) = √(h^P.κ/h) * P.outer h x := by
  rw [flank,P.root_scale hh,mul_div_cancel_left₀ _ hh.ne',outer,mul_left_comm]

theorem scale_gap {f F : ℝ → ℝ} (he : ∀ x, f (h*x) = √(h^P.κ/h) * F x)
    (t x : ℝ) : gap f t (h*x) = h^P.κ/h * gap F (t/h) x := by
  have hx : h*x+t = h*(x+t/h) := by field_simp
  rw [gap,gap,hx,he,he,← mul_sub,mul_pow,sq_sqrt (by positivity)]

theorem middle_scale (x : ℝ) : P.middle h (h*x) = h^P.κ/h * P.inner h x := by
  rw [middle,P.scale hh,P.flank_scale hh,mul_pow,sq_sqrt (by positivity),inner,mul_sub]

theorem bare {t : ℝ} (ht : |t| ≤ h) :
    Integrable (gap (P.root 1) t) ∧
    (∫ x, gap (P.root 1) t x) ≤ h^P.κ * (P.tariff * P.toll) := by
  have hu : |t/h| ≤ 1 := by rw [abs_div,abs_of_pos hh]; exact (div_le_one hh).mpr ht
  exact P.rebase hh (P.scale_gap hh (P.root_scale hh) t) (P.root_gap h hu)

theorem marked {t : ℝ} (ht : |t| ≤ h) :
    Integrable (gap (P.flank h) t) ∧
    (∫ x, gap (P.flank h) t x) ≤ h^P.κ * ((t/h)^2 * P.price * P.toll) := by
  have hu : |t/h| ≤ 1 := by rw [abs_div,abs_of_pos hh]; exact (div_le_one hh).mpr ht
  exact P.rebase hh (P.scale_gap hh (P.flank_scale hh) t) (P.outer_gap h hu)

theorem reserved : Integrable (P.middle h) ∧
    (∫ x, P.middle h x) ≤ h^P.κ * ((5*P.mass)*P.toll) :=
  P.rebase hh (P.middle_scale hh) (P.inner_gap h)

assert_kernel_only bare
assert_kernel_only marked
assert_kernel_only reserved
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
