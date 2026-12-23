import TetraStereo.Engine.RingRotorSplitMatrixStampSeries

/-! # A countable cluster of exact positions contains the phase experiment

The schedule is deterministic. Its offsets u need not be monotone, and it
need not contain the delay itself. As in delayedPath, negative offsets
are clamped to zero.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Stamp

variable {ι : Type}

open TetraStereo.Engine.RingSaddle
open Missing Missing.OU Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
    {B : ℝ → Ω → ℝ} {t : ℝ} {u : ℕ → ℝ}

def sampleLaw (μ : Measure Ω) (B : ℝ → Ω → ℝ) (t : ℝ) (u : ℕ → ℝ) (x : Initial) :=
  (pathLaw μ B t x).map (samples u)

theorem sample_state (H : Process μ ℱ B) (ht : 0 ≤ t) (hu : Accumulates u) (x : Initial) :
    (sampleLaw μ B t u x).map (readState t u) = μ.map (Prod.swap ∘ endpoint B x t) := by
  rw [sampleLaw,pathLaw,Measure.map_map (samples_meas _) (delayedPath_meas H ht _),
    Measure.map_map (readState_meas ..) ((samples_meas _).comp (delayedPath_meas H ht _))]
  exact congrArg (fun f => μ.map f) (funext fun ω =>
    samples_phase (solution x (H.continuous ω)) (H.start ω) ht hu)

variable [IsProbabilityMeasure μ]

theorem sample_zero (H : Process μ ℱ B) (hu : Accumulates u) (x : Initial) :
    (sampleLaw μ B 0 u x).map (readState 0 u) = Measure.dirac x.swap := by
  rw [sample_state H le_rfl hu]
  have he : Prod.swap ∘ endpoint B x 0 = fun _ => x.swap := by
    funext ω
    simp [endpoint,flow,memory,H.start ω]
  rw [he]
  simp

theorem sample_phase (H : Process μ ℱ B) (ht : 0 < t) (hu : Accumulates u) :
    Dom (sampleLaw μ B t u) (phase t) :=
  Dom.map (readState_meas ..) fun x => (sample_state H ht.le hu x).trans (phase_law H ht x)

theorem sample_future (H : Process μ ℱ B) (ht : 0 < t) (hu : Accumulates u) :
    Dom (sampleLaw μ B t u) (pathLaw μ B t) ∧ Dom (pathLaw μ B t) (sampleLaw μ B t u) :=
  ⟨(sample_phase H ht hu).trans (path_equivalent H ht).1,
    Dom.map (samples_meas _) fun _ => rfl⟩

assert_kernel_only sample_state
assert_kernel_only sample_zero
assert_kernel_only sample_phase
assert_kernel_only sample_future
end TetraStereo.Engine.RingSaddle.Split.Stamp
