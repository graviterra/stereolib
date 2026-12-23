import TetraStereo.Engine.RingRotorSplitMatrixCurveSwing

/-! # A finite score curve on the original molecular bath -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Spectral
open Launch (stream bath Bath Record normal)
open Launch.FiniteShift (standard)
open Inverse (Pair infoAt record info_pos record_pos segment segment_record)
open TetraStereo.Engine.RingSaddle.Profile (energy Admissible)
open TetraStereo.Engine.RingSaddle.Profile.Block (clock tail covers regular)

local instance : MeasurableSpace C(ℝ,ℝ) := borel _
local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {ι : Type} [Fintype ι] (A : Experiment ι)
  (xs : List Pair) (hp : ∀ t, 0 < record xs (noise t))
  (hi : ∀ t, A.info t = record xs (noise t))

include A hi in
theorem process_zero (s : ℝ) :
    ∀ᵐ ω ∂bath xs.length, normalized xs s ω ≠ 0 := by
  haveI : NoAtoms normal := noAtoms_gaussianReal one_ne_zero
  have h := congrArg (Measure.map (fun f : ℝ → ℝ => f s)) (common_cylinders A xs hi)
  have hm := measurable_pi_lambda _ (fun t => normalized_meas xs t)
  have hn := measurable_pi_lambda _ (fun t => A.measurable_Z t)
  rw [Measure.map_map (measurable_pi_apply s) hm,Measure.map_map (measurable_pi_apply s) hn] at h
  change (bath xs.length).map (normalized xs s) = (standard (ι ⊕ ι)).map (A.Z s) at h
  rw [ae_iff]
  simp only [not_not]
  change bath xs.length (normalized xs s ⁻¹' {0}) = 0
  rw [← Measure.map_apply (normalized_meas xs s) (measurableSet_singleton _),h,A.Z_law]
  exact measure_singleton _

include A hi in
theorem process_pair (s t : ℝ) :
    Arc.PairLaw (bath xs.length) (normalized xs s) (normalized xs t) (A.covariance s t) := by
  intro a b
  let g := fun f : ℝ → ℝ => a*f s + b*f t
  have hg : Measurable g := ((measurable_pi_apply s).const_mul _).add
    ((measurable_pi_apply t).const_mul _)
  have h := congrArg (Measure.map g) (common_cylinders A xs hi)
  have hm := measurable_pi_lambda _ (fun t => normalized_meas xs t)
  have hn := measurable_pi_lambda _ (fun t => A.measurable_Z t)
  rw [Measure.map_map hg hm,Measure.map_map hg hn] at h
  exact h.trans (A.Z_pair s t a b)

def processCurve {K : Inverse.Curve} (h : Admissible K) (hk : ∀ z, A.info z = K (noise z)) :
    ScoreCurve (bath xs.length) where
  K := K
  good := h
  Z := normalized xs
  measurable_Z := normalized_meas xs
  Z_continuous ω := (processPath xs hp ω).continuous
  both := process_both A xs hp hi
  zero := process_zero A xs hi
  pair s t := by rw [← ScoreCurve.spectral_mix A hk]; exact process_pair A xs hi s t
  bound s t := by rw [← ScoreCurve.spectral_mix A hk]; exact A.covariance_abs s t

assert_kernel_only process_zero
assert_kernel_only process_pair
assert_kernel_only processCurve
end TetraStereo.Engine.RingSaddle.Vary.Anchor
