import TetraStereo.Engine.RingRotorSplitBiasNewRUniform
import TetraStereo.Engine.RingRotorSplitBiasNewPSwing
import TetraStereo.Engine.RingRotorSplitLadderContinuous

/-! # The finite spectral and infinite stream instances of the same estimate -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (Matches model energy)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {l s t r B c m ε : ℝ} {up : Bool} (E : ScoreCurve μ)

open Inverse (infoAt Pair info_pos)
open Launch (stream)
open Vary (fullPath fullPath_eval entire_nonzero fullPath_meas fullPath_both
  full_pair full_bound rho)
open TetraStereo.Engine.RingSaddle.Profile (Admissible)

local instance rotationPathMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance rotationPathBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

/-- Normalized error as a function of the original infinite bath. -/
def streamCurve (S : ℕ → Pair) (i : ℕ) (h : Admissible (infoAt S i)) :
    ScoreCurve stream where
  K := infoAt S i
  good := h
  Z t ω := fullPath S i ω t
  measurable_Z t := (continuous_eval_const t).measurable.comp (fullPath_meas S i)
  Z_continuous ω := (fullPath S i ω).continuous
  both := fullPath_both S i
  zero t := by
    filter_upwards [fullPath_eval S i t,entire_nonzero S i t] with ω hw hn
    exact ne_of_eq_of_ne hw hn
  pair s t := by
    intro a b
    refine (Measure.map_congr ?_).trans (full_pair S i s t a b)
    filter_upwards [fullPath_eval S i s,fullPath_eval S i t] with ω hs ht
    exact congrArg₂ (fun u v => a*u + b*v) hs ht
  bound := full_bound S i

variable {ι : Type} [Fintype ι] (A : Experiment ι) {K : Inverse.Curve}

theorem spectral_mix (hi : ∀ z, A.info z = K (noise z)) (s t : ℝ) :
    A.covariance s t = mix (t-s) (energy K t - energy K s) := by
  have he (z) : A.height z = energy K z := by
    rw [Experiment.height,log_sqrt (A.info_pos z).le,hi]
    rfl
  rw [A.covariance_losses, mix, neg_sub t s,he,he]

/-- A single common Gaussian vector across all amplitudes. -/
def finiteCurve (h : Admissible K) (hi : ∀ z, A.info z = K (noise z)) :
    ScoreCurve (Launch.FiniteShift.standard (ι ⊕ ι)) where
  K := K
  good := h
  Z := A.Z
  measurable_Z := A.measurable_Z
  Z_continuous := A.Z_continuous
  both := (A.crosses 0).mono fun _ hw => hw.2
  zero t := (A.crosses t).mono fun _ hw => hw.1
  pair s t := by rw [← spectral_mix A hi]; exact A.Z_pair s t
  bound s t := by rw [← spectral_mix A hi]; exact A.covariance_abs s t

assert_kernel_only streamCurve
assert_kernel_only finiteCurve
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
