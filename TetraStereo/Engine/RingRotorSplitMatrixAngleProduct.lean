import TetraStereo.Engine.RingRotorSplitMatrixAngleMonotone

/-! # An exact nonnegative decomposition of the endpoint covariance deficit -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (energy Admissible energy_analytic)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (E : ScoreCurve μ)
  {s t d : ℝ}

theorem two_blocks {p q x y u v : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : x^2+u^2 = 1) (ht : y^2+v^2 = 1)
    (h₁ : p*x ≤ y) (h₂ : q*y ≤ x) (h₃ : q*v ≤ u) (h₄ : p*u ≤ v) :
    (p+q)/(1+p*q) ≤ x*y + u*v := by
  rw [div_le_iff₀ (by positivity)]
  have he : (x*y + u*v)*(1+p*q) - (p+q) =
      (y-p*x)*(x-q*y) + (u-q*v)*(v-p*u) := by
    linear_combination p*hs + q*ht
  rw [← sub_nonneg,he]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂))
    (mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄))

theorem partitions {p q x y : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (h₁ : p ≤ 1 ∧ p*√(1-x) ≤ √(1-y) ∧ p*√(1-y) ≤ √(1-x))
    (h₂ : q ≤ 1 ∧ q*√x ≤ √y ∧ q*√y ≤ √x) :
    (p+q)/(1+p*q) ≤ √(1-x)*√(1-y) + √x*√y := by
  have hs : √(1-x)^2 + √x^2 = 1 := by
    rw [sq_sqrt (sub_nonneg.mpr hx.2),sq_sqrt hx.1,sub_add_cancel]
  have ht : √(1-y)^2 + √y^2 = 1 := by
    rw [sq_sqrt (sub_nonneg.mpr hy.2),sq_sqrt hy.1,sub_add_cancel]
  rcases le_total x y with h|h
  · exact two_blocks hp hq hs ht h₁.2.1
      ((mul_le_of_le_one_left (sqrt_nonneg _) h₂.1).trans (sqrt_le_sqrt (sub_le_sub_left h _)))
      h₂.2.2 ((mul_le_of_le_one_left (sqrt_nonneg _) h₁.1).trans (sqrt_le_sqrt h))
  rw [mul_comm (√(1-x)),mul_comm (√x)]
  exact two_blocks hp hq ht hs h₁.2.2
    ((mul_le_of_le_one_left (sqrt_nonneg _) h₂.1).trans (sqrt_le_sqrt (sub_le_sub_left h _)))
    h₂.2.1 ((mul_le_of_le_one_left (sqrt_nonneg _) h₁.1).trans (sqrt_le_sqrt h))

assert_kernel_only two_blocks
assert_kernel_only partitions
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
