import TetraStereo.Engine.RingRotorSplitLadderJoint
import TetraStereo.Engine.RingRotorSplitLadderSpectrum
import TetraStereo.Engine.RingRotorSplitResponseBundle

/-! # Equality of laws on continuous functions under shared draws -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Vary
open Inverse (Pair record record_regular)
open Launch (Bath bath join normal β k z w first second sensitivity gaussian_combine pair_law
  join_meas rest rest_meas)
open Spectral

open Launch.FiniteShift (standard)
open Set TopologicalSpace
local instance : MeasurableSpace C(ℝ,ℝ) := borel _
local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable {κ : Type} [Fintype κ] (E : Experiment κ) (xs : List Pair)

theorem noise_cont : Continuous noise := by unfold noise; fun_prop

theorem record_cont : Continuous (fun t => record xs (noise t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (Inverse.analytic_record xs _ (noise_pos t)).continuousAt.comp noise_cont.continuousAt

theorem linear_cont (ω : Bath) : Continuous (fun t => linear (noise t) xs ω) := by
  induction xs generalizing ω with
  | nil => exact continuous_const
  | cons p xs ih =>
    have h (t : ℝ) : 1+noise t+noise t*record xs (noise t) ≠ 0 := by
      have he := noise_pos t
      have hp := (record_regular xs).1 _ he
      positivity
    have hn := noise_cont
    have hc := record_cont xs
    have ht := ih (rest ω)
    simp only [linear,z,w,k,β]
    fun_prop (disch := exact h)

def processPath (h : ∀ s, 0 < record xs (noise s)) (ω : Bath) : C(ℝ,ℝ) :=
  ⟨fun t => normalized xs t ω,(linear_cont xs ω).div (record_cont xs).sqrt
    (fun s => (sqrt_pos.mpr (h s)).ne')⟩

def spectralPath (y : κ ⊕ κ → ℝ) : C(ℝ,ℝ) := ⟨_,E.Z_continuous y⟩

private def sample (f : C(ℝ,ℝ)) (n : ℕ) := f (denseSeq ℝ n)
private theorem sample_embedding : MeasurableEmbedding sample := by
  have h : Measurable sample := measurable_pi_lambda _ fun n =>
    (continuous_eval_const (denseSeq ℝ n)).measurable
  apply h.measurableEmbedding
  intro f g hfg
  apply DFunLike.coe_injective
  apply Continuous.ext_on (denseRange_denseSeq ℝ) f.continuous g.continuous
  rintro _ ⟨n,rfl⟩
  exact congrFun hfg n

theorem process_meas (h : ∀ s, 0 < record xs (noise s)) :
    Measurable (processPath xs h) :=
  sample_embedding.measurable_comp_iff.mp
    (measurable_pi_lambda _ fun n => normalized_meas xs (denseSeq ℝ n))

theorem spectral_meas : Measurable (spectralPath E) :=
  sample_embedding.measurable_comp_iff.mp
    (measurable_pi_lambda _ fun n => E.measurable_Z (denseSeq ℝ n))

theorem common_path (h : ∀ s, 0 < record xs (noise s)) (hi : ∀ t, E.info t = record xs (noise t)) :
    (bath xs.length).map (processPath xs h) = (standard (κ ⊕ κ)).map (spectralPath E) := by
  apply sample_embedding.map_injective
  rw [Measure.map_map sample_embedding.measurable (process_meas xs h),
    Measure.map_map sample_embedding.measurable (spectral_meas E)]
  let readout : (ℝ → ℝ) → ℕ → ℝ := fun f n => f (denseSeq ℝ n)
  have hr : Measurable readout := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have H := congrArg (Measure.map readout) (common_cylinders E xs hi)
  rw [Measure.map_map hr (measurable_pi_lambda _ fun t => normalized_meas xs t),
    Measure.map_map hr (measurable_pi_lambda _ fun t => E.measurable_Z t)] at H
  exact H

assert_kernel_only common_path
end TetraStereo.Engine.RingSaddle.Vary
