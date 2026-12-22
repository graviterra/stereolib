import TetraStereo.Engine.RingRotorSplitArcBoundedPace

/-! # Probability that the endpoint signs miss an interior velocity zero -/
set_option autoImplicit false
noncomputable section
open Real Set Filter
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Spectral
open Profile
open TetraStereo.Engine.RingSaddle.Profile (model energy Matches)

open TetraStereo.Engine.RingSaddle.Profile (tolerance Source)
open MeasureTheory Launch.FiniteShift
namespace Experiment
variable {ι : Type} [Fintype ι] (E : Experiment ι)
variable {K : Inverse.Curve} {up : Bool} {c m l r ε : ℝ}

/-- A single comparison certificate for the information controls the excess
count for the true-velocity crossings in the finite spectral experiment. -/
theorem missed_switch (hl : l < r) (hi : ∀ z, E.info z = K (exp (-2*z)))
    (hk : Source K) (hc : Matches K up c m l (r+2) (ε^4))
    (he : 0 < ε) (hu : ε ≤ 1) :
    (standard (ι ⊕ ι)).real (E.missed l r 0) ≤
      (r-l)*(√(tolerance ε)/π) +
      arcsin (exp (l-c) + exp (c-r) + (exp (2*ε^4)-1))/π := by
  have hv := (ideal_cont c).intervalIntegrable l r (μ := volume)
  have hi' : IntervalIntegrable (fun _ => √(tolerance ε)/π) volume l r :=
    intervalIntegrable_const
  have hb := intervalIntegral.integral_mono_on hl.le
    (E.pace_cont.intervalIntegrable l r) (hv.add hi') (E.pace_estimate hi hk hc he hu)
  rw [intervalIntegral.integral_add hv hi',intervalIntegral.integral_const,smul_eq_mul] at hb
  have hm : Matches K up c m l r (ε^4) :=
    fun x hx => hc x ⟨hx.1, by linarith [hx.2]⟩
  have h₁ := (abs_le.mp (E.certificate_covariance (fun z _ => hi z) hm
    (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le))).2
  have h₂ := kernel_pair (l-c) (r-c)
  rw [neg_sub] at h₂
  have h₃ : E.covariance l r ≤ exp (l-c) + exp (c-r) + (exp (2*ε^4)-1) := by
    linarith only [h₁,h₂]
  have ha := div_le_div_of_nonneg_right (arcsin_le_arcsin h₃) pi_pos.le
  have hj := E.missed_endpoints hl
  have hπ : π/2/π = 1/2 := by field_simp
  rw [arccos_eq_pi_div_two_sub_arcsin,sub_div,hπ] at hj
  linarith only [ha,hj,hb,ideal_integral (l := l) (r := r) c]

assert_kernel_only missed_switch
end Experiment
end TetraStereo.Engine.RingSaddle.Spectral
