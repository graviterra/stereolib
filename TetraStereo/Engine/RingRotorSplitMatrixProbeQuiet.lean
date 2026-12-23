import TetraStereo.Engine.RingRotorSplitBiasNewRMarked
import TetraStereo.Engine.RingRotorSplitMatrixCurveMiss

/-! # The covariance tends to one on quiet portions of a tracking clock -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Spectral Response.Clock Profile.Block Wiener

variable {Ω : Type} [MeasurableSpace Ω] {μ : ℕ → Measure Ω}
  [∀ n, IsProbabilityMeasure (μ n)] (E : ∀ n, ScoreCurve (μ n))
  {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α x y : ℝ}

theorem quiet_correlation (ha : 0 < α) (h : Tracks f S L v) (hf : Continuous f)
    (hN : Long N L v) (hi : ∀ᶠ n in atTop, (E n).K = tail ha (S n) 0 (N n))
    (hxy : x < y) (hq : ∀ z ∈ Icc x y, SteadyAt f z) :
    Tendsto (fun n => (E n).covariance (x*L n) (y*L n)) atTop (𝓝 1) := by
  have ht := quiet_primitive E ha h hf hN hi hxy.le hq
  have hu : Tendsto (fun n => arccos ((E n).covariance (x*L n) (y*L n))) atTop (𝓝 0) := by
    have hv := ht.mul_const π
    rw [zero_mul] at hv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
      (fun _ => arccos_nonneg _) fun n => ?_
    have he := (E n).misses_le (mul_lt_mul_of_pos_right hxy (h.scale n))
    exact (div_le_iff₀ pi_pos).mp (sub_nonneg.mp (measureReal_nonneg.trans he))
  have he := (continuous_cos.tendsto 0).comp hu
  rw [cos_zero] at he
  exact he.congr (fun n => cos_arccos ((E n).bound _ _).1 ((E n).bound _ _).2)

assert_kernel_only quiet_correlation
end TetraStereo.Engine.RingSaddle.Vary.Anchor
