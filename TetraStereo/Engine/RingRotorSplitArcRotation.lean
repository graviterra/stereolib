import TetraStereo.Engine.RingRotorSplitArcCertificate
import TetraStereo.Engine.RingRotorSplitArcResidual

/-! # Uniform mean-square rotation on a certified switch interval -/
set_option autoImplicit false
noncomputable section
open Real Set Filter
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Spectral
open Profile
open TetraStereo.Engine.RingSaddle.Profile (model energy Matches)

namespace Experiment
variable {ι : Type} [Fintype ι] (E : Experiment ι)
variable {K : Inverse.Curve} {up : Bool} {c m l r ε s t : ℝ}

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

def rotationError (l r c ε : ℝ) :=
  3*(exp (l-c) + exp (c-r)) + 5*(exp (2*ε)-1)

/-- At every point of the interval, including both endpoints, the same
two measured anchor errors suffice. The bound is independent of rank,
offset and orientation. The anchors need not be independent. -/
theorem rotation_mse
    (hi : ∀ z ∈ Icc l r, E.info z = K (exp (-2*z)))
    (hc : Matches K up c m l r ε) (hs : s ∈ Icc l r) :
    E.mse l s r (leftWeight (s-c)) (rightWeight (s-c)) ≤ rotationError l r c ε := by
  have h {z w : ℝ} (hz : z ∈ Icc l r) (hw : w ∈ Icc l r) := E.certificate_covariance hi hc hz hw
  have hl : l ∈ Icc l r := ⟨le_rfl,hs.1.trans hs.2⟩
  have hr : r ∈ Icc l r := ⟨hs.1.trans hs.2,le_rfl⟩
  rw [E.mse_eq]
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

theorem rotationError_limit {l r c ε : ℕ → ℝ}
    (hl : Tendsto (fun n => l n-c n) atTop atBot)
    (hr : Tendsto (fun n => c n-r n) atTop atBot) (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => rotationError (l n) (r n) (c n) (ε n)) atTop (𝓝 0) := by
  have h := ((tendsto_exp_atBot.comp hl).add (tendsto_exp_atBot.comp hr)).const_mul 3
  simpa only [rotationError, Function.comp_def,add_zero,mul_zero,exp_zero,sub_self] using
    h.add (((Real.continuous_exp.continuousAt.tendsto.comp (he.const_mul 2)).sub_const 1).const_mul 5)

assert_kernel_only rotation_mse
assert_kernel_only rotationError_limit
end Experiment
end TetraStereo.Engine.RingSaddle.Spectral
