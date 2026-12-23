import TetraStereo.Engine.RingRotorSplitLadderClosed

/-! # All Gaussian projections at infinite horizon, including the cross-amplitude formula -/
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

def kernel (F : ℝ → ℝ) (s t : ℝ) :=
  (amplitude s * F (noise s) + amplitude t * F (noise t)) / (amplitude s + amplitude t)

theorem shared_limit (i : ℕ) (s t : ℝ) :
    Tendsto (fun n => shared s t (segment S i n)) atTop (𝓝 (kernel (infoAt S i) s t)) := by
  have hp : 0 < amplitude s + amplitude t := add_pos (exp_pos _) (exp_pos _)
  refine ((((Inverse.converges S i (noise_pos s)).const_mul (amplitude s)).add
    ((Inverse.converges S i (noise_pos t)).const_mul (amplitude t))).div_const
    (amplitude s+amplitude t)).congr fun n => ?_
  rw [div_eq_iff hp.ne',mul_comm (shared ..),shared_identity,segment_record]

variable {ι : Type*} [Fintype ι] (s c : ι → ℝ)

theorem full_projection (i : ℕ) :
    stream.map (fun ω => ∑ j, c j * fullVector S (noise_pos (s j)) i ω) =
      gaussianReal 0 (∑ j, ∑ k, c j*c k * kernel (infoAt S i) (s j) (s k)).toNNReal := by
  let f := fun (j : ι) => fullVector S (noise_pos (s j)) i
  let g := fun (j : ι) (n : ℕ) => rawVector S (noise_pos (s j)) i n
  have ht : Tendsto (fun n => ∑ j, c j • g j n) atTop (𝓝 (∑ j, c j • f j)) :=
    tendsto_finset_sum _ fun j _ => (mean_square S (noise_pos (s j)) i).const_smul _
  have hv : Tendsto (fun n => spread s c (segment S i n)) atTop
      (𝓝 (∑ j, ∑ k, c j*c k * kernel (infoAt S i) (s j) (s k))) :=
    tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun k _ =>
      (shared_limit S i (s j) (s k)).const_mul _
  refine (Measure.map_congr (Filter.EventuallyEq.symm (linear_eval Finset.univ c f))).trans (closed_normal ht hv ?_)
  intro n
  have h := (mix_law s c (segment S i n)).2
  rw [← Launch.truncate_stream,
    Measure.map_map (mix_meas ..) (Launch.truncate_meas _)] at h
  refine (Measure.map_congr ?_).trans h
  filter_upwards [linear_eval Finset.univ c (fun j => g j n),
    ae_all_iff.mpr fun j => (raw_lp S (noise_pos (s j)) i n).coeFn_toLp] with ω hw he
  rw [hw]
  simp only [Function.comp_apply,mix,linear_truncated]
  exact Finset.sum_congr rfl fun j _ => congrArg (c j * ·) (he j)
assert_kernel_only full_projection
end TetraStereo.Engine.RingSaddle.Vary
