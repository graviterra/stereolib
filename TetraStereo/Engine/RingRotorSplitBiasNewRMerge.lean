import TetraStereo.Engine.RingRotorSplitBiasNewRRecenter

/-! # Uniform rotation on the whole interval between common probes -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Spectral Spectral.Experiment Response.Clock
variable {L C : ℕ → ℝ} {l r z d : ℝ}

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : (n:ℕ) → Measure (Ω n)}
    (E : (n:ℕ) → ScoreCurve (μ n)) {R A B : ℕ → ℝ}

theorem recentered_limit
    (hc : Tendsto (fun n => (E n).risk (A n) (B n) (C n)) atTop (𝓝 0))
    (hr : Tendsto (fun n => R n-C n) atTop (𝓝 0)) :
    Tendsto (fun n => (E n).risk (A n) (B n) (R n)) atTop (𝓝 0) := by
  have ht := ENNReal.tendsto_ofReal (hr.pow 2)
  simp only [zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero] at ht
  have hh := ENNReal.Tendsto.const_mul (a := 3) (hc.add (ht.add ht)) (Or.inr (by norm_num))
  simp only [add_zero,mul_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun n => zero_le _) (fun n => (E n).move_risk ..)

variable [∀ n, IsProbabilityMeasure (μ n)] {a b : ℝ}

theorem wide_limit (hL : Tendsto L atTop atTop) (hl : l < z) (hr : z < r)
    (hz : Tendsto (fun n => C n/L n) atTop (𝓝 z)) (ha : a < l) (hb : r < b)
    (h₁ : Tendsto (fun n => (E n).primitive (a*L n) (l*L n)) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => (E n).primitive (r*L n) (b*L n)) atTop (𝓝 0))
    (hc : Tendsto (fun n => (E n).risk (l*L n) (r*L n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => (E n).risk (a*L n) (b*L n) (C n)) atTop (𝓝 0) := by
  obtain ⟨hu,hv⟩ := margins hL hl hr hz
  have hx : Tendsto (fun n => l*L n-C n) atTop atBot := by
    simpa only [Function.comp_def,neg_sub] using tendsto_neg_atTop_atBot.comp hu
  have hy : Tendsto (fun n => C n-r*L n) atTop atBot := by
    simpa only [Function.comp_def,neg_sub] using tendsto_neg_atTop_atBot.comp hv
  have ht := ENNReal.tendsto_ofReal (((tendsto_exp_atBot.comp hx).add (tendsto_exp_atBot.comp hy)).pow 2)
  have hh := ENNReal.Tendsto.const_mul (a := 3) (((hc.add
    (ENNReal.tendsto_ofReal ((h₁.const_mul π).pow 2))).add
    (ENNReal.tendsto_ofReal ((h₂.const_mul π).pow 2))).add (ht.add ht)) (Or.inr (by norm_num))
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero,ENNReal.ofReal_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun n => zero_le _) ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  exact (E n).risk_bound (mul_lt_mul_of_pos_right ha hn) (mul_lt_mul_of_pos_right hb hn) _

assert_kernel_only recentered_limit
assert_kernel_only wide_limit
end TetraStereo.Engine.RingSaddle.Profile.Block
