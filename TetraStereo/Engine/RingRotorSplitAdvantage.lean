import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorSampledPrecision

/-!
# A position at one BAOAB step versus the exact delayed free phase

These are squared Gaussian shift coefficients for a known initial position
and a unit velocity change. The statistical experiment comparison is on paper.
-/
set_option autoImplicit false
noncomputable section
open Set
namespace TetraStereo.Engine.RingSaddle.Sampled

private theorem shear_deriv (t : ℝ) :
    HasDerivAt shear ((1 - shear t ^ 2) / 2) t := by
  have h := (hasDerivAt_id' t).neg.exp
  have hp : 0 < 1 + Real.exp (-t) := by positivity
  have hd := (h.const_sub 1).div (h.const_add 1) hp.ne'
  convert hd using 1
  unfold shear
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- A strict cubic lower bound on the variance of the free displacement
conditional on the terminal velocity. -/
theorem bridge_cubic {t : ℝ} (ht : 0 < t) :
    2 * shear t ^ 3 / 3 < t - 2 * shear t := by
  let f := fun x : ℝ => x - 2 * shear x - 2 * shear x ^ 3 / 3
  have hd (x : ℝ) : HasDerivAt f (shear x ^ 4) x := by
    have h := shear_deriv x
    convert ((hasDerivAt_id' x).sub (h.const_mul 2)).sub
      (((h.pow 3).const_mul 2).div_const 3) using 1
    norm_num
    ring
  have hm : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ fun x hx => ?_
    · exact (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hd x).deriv]
    have hs : 0 < shear x :=
      div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))) (by positivity)
    positivity
  have hl := hm self_mem_Ici (show t ∈ Ici 0 from ht.le) ht
  have hz : f 0 = 0 := by simp [f, shear]
  rw [hz] at hl
  exact sub_pos.mp hl

/-- The full exact phase must match both coordinates, so the final velocity
gap in stepCost is zero. The right side is the one-position BAOAB cost. -/
theorem phase_lt_one_position {t : ℝ} (ht : 0 < t) :
    stepCost t 1 0 < (1 + Real.exp (-t)) ^ 2 / ((1 - Real.exp (-t) ^ 2) / 2) := by
  have ha : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hc : 0 < shear t := div_pos (sub_pos.mpr ha) (by positivity)
  have hb := bridge_variance_pos ht
  have hv := velocity_variance_pos ht
  have h₁ : Real.exp (-t) ^ 2 / ((1 - Real.exp (-t) ^ 2) / 2) < 1 / (2 * shear t) := by
    rw [div_lt_div_iff₀ hv (by positivity)]
    unfold shear
    have hp : 0 < 1 + Real.exp (-t) := by positivity
    field_simp
    nlinarith only [mul_pos (sq_pos_of_pos (sub_pos.mpr ha))
      (show 0 < 1 + 3 * Real.exp (-t) by positivity)]
  have h₂ : shear t ^ 2 / (t - 2 * shear t) < 3 / (2 * shear t) := by
    rw [div_lt_div_iff₀ hb (by positivity)]
    nlinarith only [bridge_cubic ht]
  have h₃ : (1 + Real.exp (-t)) ^ 2 / ((1 - Real.exp (-t) ^ 2) / 2) =
      1 / (2 * shear t) + 3 / (2 * shear t) := by
    unfold shear
    have hp : 0 < 1 + Real.exp (-t) := by positivity
    have hq : 0 < 1 - Real.exp (-t) := sub_pos.mpr ha
    have hr : 0 < 1 - Real.exp (-t) ^ 2 := by linarith
    field_simp
    ring
  rw [h₃]
  simpa [stepCost] using add_lt_add h₁ h₂

assert_kernel_only bridge_cubic
assert_kernel_only phase_lt_one_position

end TetraStereo.Engine.RingSaddle.Sampled
end
