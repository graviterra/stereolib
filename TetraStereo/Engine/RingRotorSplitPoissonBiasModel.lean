import TetraStereo.Engine.RingRotorSplitWienerLaplace
import TetraStereo.Engine.RingRotorSplitTimeBias

/-!
# Exponential tilts at a fixed positive range

This defines a probability measure by weighting the original experiment.
No changed-drift process construction is used.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {c k : ℝ}

def stoppedTilt (B : ℝ → Ω → ℝ) (k c : ℝ) (μ : Measure Ω) :=
  μ.withDensity (fun ω => ENNReal.ofReal (terminal B k c ω))

theorem Process.tilt_opposite (P : Process μ ℱ B) (c k : ℝ) :
    stoppedTilt B k c μ = (stoppedTilt B (-k) c μ).withDensity
      (fun ω => ENNReal.ofReal (exp (2*k*B (time B c ω) ω))) := by
  have hm : Measurable (terminal B (-k) c) :=
    ((measurable_const.mul (P.value_meas c)).sub
      (((P.time_meas c).mul measurable_const).div_const _)).exp
  have he : Measurable (fun ω => exp (2*k*B (time B c ω) ω)) :=
    (measurable_const.mul (P.value_meas c)).exp
  unfold stoppedTilt
  rw [← withDensity_mul μ hm.ennreal_ofReal he.ennreal_ofReal]
  congr 1
  funext ω
  rw [Pi.mul_apply]
  unfold terminal weight
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  ring

variable [IsProbabilityMeasure μ]

theorem Process.tilt_apply (P : Process μ ℱ B) (hc : 0 ≤ c) (k : ℝ) (E : Set Ω) :
    stoppedTilt B k c μ E = ENNReal.ofReal (∫ ω in E, terminal B k c ω ∂μ) := by
  rw [stoppedTilt,withDensity_apply']
  exact (ofReal_integral_eq_lintegral_ofReal (P.term_int hc k).integrableOn
    (Eventually.of_forall fun _ => (exp_pos _).le)).symm

theorem Process.tilt_real (P : Process μ ℱ B) (hc : 0 ≤ c) (k : ℝ) (E : Set Ω) :
    (stoppedTilt B k c μ).real E = ∫ ω in E, terminal B k c ω ∂μ := by
  rw [measureReal_def,P.tilt_apply hc,ENNReal.toReal_ofReal]
  exact integral_nonneg fun _ => (exp_pos _).le

theorem Process.tilt_probability (P : Process μ ℱ B) (hc : 0 ≤ c) (k : ℝ) :
    IsProbabilityMeasure (stoppedTilt B k c μ) := by
  constructor
  rw [P.tilt_apply hc,setIntegral_univ,P.term_mean hc, ENNReal.ofReal_one]

theorem Process.tilt_optimal (P : Process μ ℱ B) (hc : 0 < c) (hk : 0 < k)
    {p : Ω → ℝ} (hp : Measurable p) (hb : ∀ ω, p ω ∈ Icc (0:ℝ) 1) :
    SplitTime.signRisk (stoppedTilt B k c μ) (stoppedTilt B (-k) c μ)
      ((finishUp B c).indicator 1) ≤
    SplitTime.signRisk (stoppedTilt B k c μ) (stoppedTilt B (-k) c μ) p := by
  letI := P.tilt_probability hc.le k
  letI := P.tilt_probability hc.le (-k)
  refine SplitTime.optimal_bit (P.up_meas c) (measurable_const.mul (P.value_meas c))
    (P.tilt_opposite c k) ?_ hp hb
  have ha : stoppedTilt B (-k) c μ ≪ μ := withDensity_absolutelyContinuous _ _
  filter_upwards [ha.ae_le P.path] with ω hw
  have he : B (time B c ω) ω =
      topAt B c ω - c * (1-Extrema.mark (track B ω) c) := hw.endpoint hc
  have hm := P.top_mem hc.le hw
  rw [he]
  constructor
  · intro h
    have ht : Extrema.mark (track B ω) c = 1 := h
    simpa only [ht,sub_self,mul_zero,sub_zero] using mul_nonneg (show 0 ≤ 2*k by positivity) hm.1
  · intro h
    have ht := (Extrema.mark_cases (track B ω) c).resolve_right h
    rw [ht,sub_zero,mul_one]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hm.2)

assert_kernel_only Process.tilt_opposite
assert_kernel_only Process.tilt_probability
assert_kernel_only Process.tilt_optimal
end TetraStereo.Engine.RingSaddle.Wiener
end
