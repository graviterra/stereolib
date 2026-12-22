import TetraStereo.Engine.RingRotorSplitWidthDrift

/-! # Uniform exponential bounds for the physical scalar storage oscillations -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open Split Split.Storage

variable {ι : Type*} [Fintype ι] [Unique ι] {S : Schedule ι} {x : ℕ → ℝ}
    {K c C s a W : ℝ} {L : ℝ≥0} (D : Device ι) (H : CompactSteps S)
    (hx : ∀ j, S.a j / S.b j = exp (x j)) (hk : ∀ j, |x j| ≤ K)
    (hc : 0 < c) (hl : c ≤ H.lo) (hu : H.hi ≤ C)

include hx hk hc hl hu

omit [Unique ι] in
theorem radius_upper (hW : 0 < W) (hw : ∀ j, D.radius j ≤ W) (j : ℕ) :
    0 ≤ D.oscillation H j ∧ D.oscillation H j ≤
      exp (-walkSum x (j+1)+(log (C*(2*W))+slack K c C)) := by
  have hC := H.hhi.trans_le hu
  have ht := (drift_bounds H hx hk hc hl hu (j+1)).1
  have hh := D.nonneg j
  refine ⟨D.osc_nn H _,(D.osc_le H _).trans ?_⟩
  rw [Device.weight,Device.mesh,← mul_div_assoc]
  refine (div_le_div₀ (by positivity) (mul_le_mul hu
    (mul_le_mul_of_nonneg_left (hw j) (by norm_num : (0:ℝ) ≤ 2)) (by positivity) hC.le)
      (exp_pos _) ht).trans_eq ?_
  rw [show -walkSum x (j+1)+(log (C*(2*W))+slack K c C) =
    log (C*(2*W)) - (walkSum x (j+1)-slack K c C) by ring,
    exp_sub (log (C*(2*W))),exp_log (by positivity)]

theorem radius_lower (hL : 0 < (L:ℝ)) (hi : ∀ j, AntilipschitzWith L (frame S j))
    (ha : 0 < a) (j : ℕ) (hw : a * ((j:ℝ)+1)^(-s) ≤ D.mesh j) :
    exp (-walkSum x (j+1) - (slack K c C - log (a / L)) - s * log ((j:ℝ)+1)) ≤
      D.oscillation H j := by
  have ht := (drift_bounds H hx hk hc hl hu (j+1)).2
  have hh := abs_pos.mpr (scale_ne S (fun n => (H.step n).ne') (j+1))
  have hf := D.nonneg j
  have hw' := div_le_div₀ (by unfold Device.mesh; positivity) hw hh ht
  have hb := (div_le_iff₀' hL).mpr
    (show a * ((j:ℝ)+1)^(-s) / exp (walkSum x (j+1) + slack K c C)
      ≤ L * D.oscillation H j from hw'.trans (D.osc_lower H j (hi j)))
  refine le_trans (le_of_eq ?_) hb
  rw [show -walkSum x (j+1) - (slack K c C - log (a / L)) - s * log ((j:ℝ)+1) =
    log (a / L) + log ((j:ℝ)+1)*(-s) - (walkSum x (j+1)+slack K c C) by ring,
    exp_sub,exp_add,exp_log (by positivity),← rpow_def_of_pos (by positivity)]
  ring

assert_kernel_only radius_upper
assert_kernel_only radius_lower

end TetraStereo.Engine.RingSaddle.Width
