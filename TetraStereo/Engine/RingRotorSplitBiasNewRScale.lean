import TetraStereo.Engine.RingRotorSplitBiasNewRUniform

/-! # Exponential precision on linearly growing switch intervals -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Spectral Spectral.Experiment Response.Clock
variable {L C : ℕ → ℝ} {l r z d : ℝ}

private theorem vanish (hd : 0 < d) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => (L n)^2 * exp (-d*L n)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (hL.const_mul_atTop hd)).div_const (d^2)
  rw [zero_div] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply,neg_mul]
  field_simp

private theorem small_exp (hd : 0 < d) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => (L n)^2 * (exp (2 * exp (-d*L n)^4)-1)) atTop (𝓝 0) := by
  have hv : Tendsto (fun n => exp (-d*L n)^4) atTop (𝓝 0) := by
    simpa using (decay hd hL).pow 4
  have hz : Tendsto (fun n => L n ^ 2 * exp (-d*L n)^4) atTop (𝓝 0) := by
    have ht := vanish (show 0 < 4*d by positivity) hL
    refine ht.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hh := (hz.const_mul 2).mul ((hv.const_mul 2).rexp)
  simp only [mul_zero,zero_mul] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun n => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (one_le_exp (by positivity)))) ?_
  intro n
  let x := 2 * exp (-d*L n)^4
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  have hu := mul_le_mul_of_nonneg_left (show exp x - 1 ≤ x * exp x by linarith)
    (sq_nonneg (L n))
  unfold x at hu
  linarith only [hu]

theorem square_rotation_limit (hd : 0 < d) (hL : Tendsto L atTop atTop)
    (hl : l < z) (hr : z < r) (hz : Tendsto (fun n => C n/L n) atTop (𝓝 z)) :
    Tendsto (fun n => (L n)^2 * rotationError (l*L n) (r*L n) (C n)
      (exp (-d*L n)^4)) atTop (𝓝 0) := by
  let a := (z-l)/2
  let b := (r-z)/2
  have ha : 0 < a := half_pos (sub_pos.mpr hl)
  have hb : 0 < b := half_pos (sub_pos.mpr hr)
  have h := (((vanish ha hL).add (vanish hb hL)).const_mul 3).add ((small_exp hd hL).const_mul 5)
  simp only [add_zero,mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    unfold rotationError
    have h₀ : 0 ≤ exp (2 * exp (-d*L n)^4)-1 :=
      sub_nonneg.mpr (one_le_exp (by positivity))
    positivity
  filter_upwards [hL.eventually (eventually_gt_atTop 0),
    hz.eventually (lt_mem_nhds (show l+a < z by unfold a; linarith)),
    hz.eventually (gt_mem_nhds (show z < r-b by unfold b; linarith))] with n hn h₁ h₂
  have hp := (lt_div_iff₀ hn).mp h₁
  have hq := (div_lt_iff₀ hn).mp h₂
  have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show l*L n-C n ≤ -a*L n by linarith)) (sq_nonneg (L n))
  have hf := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show C n-r*L n ≤ -b*L n by linarith)) (sq_nonneg (L n))
  unfold rotationError
  linarith only [he,hf]

assert_kernel_only square_rotation_limit
end TetraStereo.Engine.RingSaddle.Profile.Block
