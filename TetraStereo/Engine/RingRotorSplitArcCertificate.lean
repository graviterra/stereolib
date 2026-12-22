import TetraStereo.Engine.RingRotorSplitArcCoefficients

/-! # From a certificate on log information to the joint error kernel -/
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

theorem certificate_covariance
    (hi : ∀ z ∈ Icc l r, E.info z = K (exp (-2*z)))
    (hc : Matches K up c m l r ε)
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) :
    |E.covariance s t - rotationKernel (s-c) (t-c)| ≤ exp (2*ε) - 1 := by
  let H := TetraStereo.Engine.RingSaddle.Profile.energy (model up c)
  have hp (z) (hz : z ∈ Icc l r) : |E.height z - (m+H z)| ≤ ε := by
    rw [height,log_sqrt (E.info_pos z).le,hi z hz]
    exact hc z hz
  have hd : |(E.height t-E.height s) - (H t-H s)| ≤ 2*ε := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hp s hs)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hp t ht)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hq : E.covariance s t = mix (t-s) (E.height t-E.height s) := by
    rw [E.covariance_losses,mix,neg_sub t s]
  have hr : mix (t-s) (H t-H s) = rotationKernel (s-c) (t-c) := mix_model up c s t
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
end Experiment
end TetraStereo.Engine.RingSaddle.Spectral
