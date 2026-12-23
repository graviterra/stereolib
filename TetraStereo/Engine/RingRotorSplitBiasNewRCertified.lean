import TetraStereo.Engine.RingRotorSplitBiasNewRResidual

/-! # A pointwise two-anchor error bound for any continuous score law -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (Matches model energy)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {l s t r B c m ε : ℝ} {up : Bool} (E : ScoreCurve μ)

theorem certificate_covariance
    (hc : Matches E.K up c m l r ε)
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) :
    |E.covariance s t - Profile.rotationKernel (s-c) (t-c)| ≤ exp (2*ε) - 1 := by
  let H := TetraStereo.Engine.RingSaddle.Profile.energy (model up c)
  have hp (z) (hz : z ∈ Icc l r) : |energy E.K z - (m+H z)| ≤ ε := by
    exact hc z hz
  have hd : |(energy E.K t-energy E.K s) - (H t-H s)| ≤ 2*ε := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hp s hs)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hp t ht)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hq : E.covariance s t = mix (t-s) (energy E.K t-energy E.K s) := rfl
  have hr : mix (t-s) (H t-H s) = Profile.rotationKernel (s-c) (t-c) := mix_model up c s t
  have h₁ := compare_mix (d := t-s) hd
  rw [← hq,hr] at h₁
  rw [abs_sub_comm] at hd
  have h₂ := compare_mix (d := t-s) hd
  rw [← hq,hr] at h₂
  have he : 0 ≤ exp (2*ε)-1 :=
    sub_nonneg.mpr (Real.one_le_exp (by linarith [(abs_nonneg _).trans hd]))
  have hu := mul_le_of_le_one_right he (E.covariance_abs s t).2
  have hv := mul_le_of_le_one_right he (kernel_le_one (s-c) (t-c))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

assert_kernel_only certificate_covariance
private theorem estimate {a b u v w d p q : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hh : a^2+b^2 = 1)
    (hd : 0 ≤ d) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : a-u ≤ p+d) (hv : b-v ≤ q+d) (hw : w ≤ p+q+d) :
    1+(a^2+b^2+2*a*b*w)-2*a*u-2*b*v ≤ 3*(p+q)+5*d := by
  have h₁ := (mul_le_mul_of_nonneg_left hu ha.1).trans
    (mul_le_of_le_one_left (add_nonneg hp hd) ha.2)
  have h₂ := (mul_le_mul_of_nonneg_left hv hb.1).trans
    (mul_le_of_le_one_left (add_nonneg hq hd) hb.2)
  have h₃ := (mul_le_mul_of_nonneg_left hw
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha.1) hb.1)).trans
    (mul_le_of_le_one_left (add_nonneg (add_nonneg hp hq) hd)
      (show 2*a*b ≤ 1 by nlinarith [sq_nonneg (a-b)]))
  linarith only [hh,h₁,h₂,h₃]

open Experiment (rotationError)
theorem rotation_mse
    (hc : Matches E.K up c m l r ε) (hs : s ∈ Icc l r) :
    (∫ ω, E.error l r c s ω ^ 2 ∂μ) ≤ rotationError l r c ε := by
  have h {z w : ℝ} (hz : z ∈ Icc l r) (hw : w ∈ Icc l r) := E.certificate_covariance hc hz hw
  have hl : l ∈ Icc l r := ⟨le_rfl,hs.1.trans hs.2⟩
  have hr : r ∈ Icc l r := ⟨hs.1.trans hs.2,le_rfl⟩
  unfold error
  rw [E.mse]
  unfold rotationError
  apply estimate (weight_bounds _).1 (weight_bounds _).2 (weight_unit _)
    ((abs_nonneg _).trans (h hl hr)) (exp_pos _).le (exp_pos _).le
  · linarith only [(abs_le.mp (h hl hs)).1,kernel_left (l-c) (s-c)]
  · have ha := kernel_right (s-c) (r-c)
    rw [neg_sub] at ha
    linarith only [(abs_le.mp (h hs hr)).1,ha]
  · have ha := kernel_pair (l-c) (r-c)
    rw [neg_sub] at ha
    linarith only [(abs_le.mp (h hl hr)).2,ha]

assert_kernel_only rotation_mse
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
