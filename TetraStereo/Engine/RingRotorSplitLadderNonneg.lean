import TetraStereo.Engine.RingRotorSplitLadderFull

/-! # The infinite covariance quadratic form is nonnegative -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Vary
open Inverse (Pair record record_regular)
open Launch (Bath bath join normal β k z w first second sensitivity gaussian_combine pair_law
  join_meas rest rest_meas)
open Spectral

open Inverse (segment window window_regular window_mono segment_record infoAt)
open Launch (stream fresh)
open Filter Topology
variable {x : ℝ} (S : ℕ → Pair)

variable {ι : Type*} [Fintype ι] (s c : ι → ℝ)

theorem full_nonneg (i : ℕ) :
    0 ≤ ∑ j, ∑ k, c j*c k * kernel (infoAt S i) (s j) (s k) := by
  have hv : Tendsto (fun n => spread s c (segment S i n)) atTop
      (𝓝 (∑ j, ∑ k, c j*c k * kernel (infoAt S i) (s j) (s k))) :=
    tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun k _ =>
      (shared_limit S i (s j) (s k)).const_mul _
  exact ge_of_tendsto hv (Eventually.of_forall fun n => (mix_law s c (segment S i n)).1)
assert_kernel_only full_nonneg
end TetraStereo.Engine.RingSaddle.Vary
