import TetraStereo.Engine.RingRotorSplitCaptureLevels

/-! # Measurability of the conditional fixed-level test on the joint record -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

local instance levelClockSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance levelClockBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Vary.Anchor

open Spectral

open Launch (Bath)
variable {ι : Type} [Fintype ι] {t : ι → ℝ}

variable {M : Option ℕ} {Y : Ω → ℕ → ℝ}

omit [IsProbabilityMeasure μ] in
theorem levelValue_meas (ha : 0 < a) (hm : covers 1 M) (t : ι → ℝ) (x : ℝ)
    (φ : ProbeTest ι) (hx : ∀ i, Measurable fun ω => Y ω i)
    {p : Ω → Packet} (hp : AEMeasurable p μ) :
    AEMeasurable (fun ω => levelValue ha hm t x φ (SplitExit.walk (Y ω)) (p ω)) μ := by
  let q := hp.mk p
  have hq : Measurable q := hp.measurable_mk
  have hF : Measurable (fun y : Ω × C(ℝ,ℝ) => φ (q y.1,fun i => y.2 (t i*x))) :=
    φ.continuous.measurable.comp ((hq.comp measurable_fst).prodMk
      (measurable_pi_lambda _ fun i => (continuous_eval_const _).measurable.comp measurable_snd))
  have H := path_expectation ha hm hx (fun ω g => φ (q ω,fun i => g (t i*x))) hF
  refine H.aemeasurable.congr ?_
  filter_upwards [hp.ae_eq_mk] with ω hw
  exact congrArg (levelValue ha hm t x φ (SplitExit.walk (Y ω))) hw.symm

assert_kernel_only levelValue_meas
end TetraStereo.Engine.RingSaddle.Wiener
