import TetraStereo.Engine.RingRotorSplitBiasNewRCertified

/-! # Supremum inside the expectation on every certified switch window -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (Matches model energy)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {l s t r B c m ε : ℝ} {up : Bool} (E : ScoreCurve μ)

open Experiment (rotationError)
open Uniform (worst Band)

theorem error_cont (l r c : ℝ) (ω : Ω) :
    Continuous fun t => E.error l r c t ω := by
  have hp : Continuous (fun t => √(Profile.rise (t-c))) := by unfold Profile.rise; fun_prop
  have hd (t) : √(Profile.rise (t-c)) ≠ 0 := (sqrt_pos.mpr (Profile.rise_pos _)).ne'
  refine (E.Z_continuous ω).sub (Continuous.add ?_ ?_)
  · exact (continuous_const.div hp hd).mul continuous_const
  exact (((continuous_id.sub continuous_const).rexp).div hp hd).mul continuous_const

theorem error_band {a b : ℝ} (hab : a < b) (hs : Icc a b ⊆ Icc l r)
    (hc : Matches E.K up c m l r ε) :
    Band μ (E.error l r c) a b (rotationError l r c ε) := by
  have ha := hs (left_mem_Icc.mpr hab.le)
  have h₀ := (abs_nonneg _).trans (E.certificate_covariance hc ha ha)
  refine ⟨?_,fun t _ => (E.error_lp l r c t).integrable_sq,
    fun _ ht => E.rotation_mse hc (hs ht),?_,fun _ _ h => E.error_increment l r c h,
    E.error_cont l r c⟩
  · unfold rotationError
    positivity
  intro s t
  exact ((E.error_lp l r c t).sub (E.error_lp l r c s)).integrable_sq

/-- Uniform mean-square approximation on the common noise stream, with
the supremum taken before averaging. The anchors can be correlated. -/
theorem uniform_rotation {a b : ℝ} (hab : a < b) (hs : Icc a b ⊆ Icc l r)
    (hc : Matches E.K up c m l r ε) :
    let B := rotationError l r c ε
    AEMeasurable (worst (E.error l r c) a b) μ ∧
    (∫⁻ ω, worst (E.error l r c) a b ω ∂μ) ≤ ENNReal.ofReal (B+4*√B*(b-a)) :=
  ⟨(E.error_band hab hs hc).worst_ae hab,(E.error_band hab hs hc).uniform hab⟩

assert_kernel_only error_band
assert_kernel_only uniform_rotation
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
