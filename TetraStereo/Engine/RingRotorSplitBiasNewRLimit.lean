import TetraStereo.Engine.RingRotorSplitBiasNewRScale

/-! # Uniform-in-path mean-square convergence on entire growing switch intervals -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Spectral Spectral.Experiment Response.Clock
variable {L C : ℕ → ℝ} {l r z d : ℝ}

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : (n:ℕ) → Measure (Ω n)}
    (E : (n:ℕ) → ScoreCurve (μ n)) {up : Bool} {m : ℕ → ℝ}

theorem uniform_error_limit (hd : 0 < d) (hL : Tendsto L atTop atTop)
    (hl : l < z) (hr : z < r) (hz : Tendsto (fun n => C n/L n) atTop (𝓝 z))
    (hc : ∀ᶠ n in atTop, Matches (E n).K up (C n) (m n) (l*L n) (r*L n) (exp (-d*L n)^4)) :
    Tendsto (fun n => ∫⁻ ω, Uniform.worst ((E n).error (l*L n) (r*L n) (C n))
      (l*L n) (r*L n) ω ∂μ n) atTop (𝓝 0) := by
  let B := fun n => rotationError (l*L n) (r*L n) (C n) (exp (-d*L n)^4)
  obtain ⟨h₁,h₂⟩ := margins hL hl hr hz
  have hx : Tendsto (fun n => l*L n-C n) atTop atBot := by
    simpa only [Function.comp_def,neg_sub] using tendsto_neg_atTop_atBot.comp h₁
  have hy : Tendsto (fun n => C n-r*L n) atTop atBot := by
    simpa only [Function.comp_def,neg_sub] using tendsto_neg_atTop_atBot.comp h₂
  have hB : Tendsto B atTop (𝓝 0) := rotationError_limit hx hy
    (show Tendsto (fun n => exp (-d*L n)^4) atTop (𝓝 0) by simpa using (decay hd hL).pow 4)
  have hp := hL.eventually (eventually_gt_atTop 0)
  have hA : Tendsto (fun n => L n * √(B n)) atTop (𝓝 0) := by
    have h := (square_rotation_limit hd hL hl hr hz).sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr' ?_
    filter_upwards [hp] with n hn
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le]
  have h := hB.add (hA.const_mul (4*(r-l)))
  rw [mul_zero,add_zero] at h
  have ht := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => zero_le _) ?_
  filter_upwards [hp,hc] with n hn hm
  have hb := mul_lt_mul_of_pos_right (hl.trans hr) hn
  refine ((E n).uniform_rotation hb (Set.Subset.refl _) hm).2.trans ?_
  apply ENNReal.ofReal_le_ofReal
  unfold B
  exact le_of_eq (by ring)

assert_kernel_only uniform_error_limit
end TetraStereo.Engine.RingSaddle.Profile.Block
