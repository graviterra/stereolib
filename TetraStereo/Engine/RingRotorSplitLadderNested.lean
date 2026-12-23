import TetraStereo.Engine.RingRotorSplitLadderRice
import TetraStereo.Engine.RingRotorSplitStream

/-! # Joint score law at nested lengths on one infinite stream -/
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

def raw (x : ℝ) (i n : ℕ) := linear x (segment S i n)

@[fun_prop] theorem raw_meas (x : ℝ) (i n : ℕ) : Measurable (raw S x i n) :=
  linear_meas ..

theorem linear_truncated (x : ℝ) (xs : List Pair) (ω : Bath) :
    linear x xs (Launch.truncate xs.length ω) = linear x xs ω := by
  induction xs generalizing ω with
  | nil => rfl
  | cons p xs ih =>
    rw [linear,linear,List.length_cons,Launch.truncate,
      show rest (Launch.push (ω 0) (Launch.truncate xs.length (rest ω))) =
        Launch.truncate xs.length (rest ω) from rfl,ih]
    rfl

theorem raw_law (hx : 0 < x) (i n : ℕ) :
    stream.map (raw S x i n) = gaussianReal 0 (window S i n x).toNNReal := by
  have h := linear_law hx (segment S i n)
  rw [← Launch.truncate_stream,Measure.map_map (linear_meas ..) (Launch.truncate_meas _),
    show linear x (segment S i n) ∘ Launch.truncate (segment S i n).length =
      raw S x i n from funext (linear_truncated _ _),segment_record] at h
  exact h

theorem nested_energy {y t a r : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    z a x r y*z a x r t + w a x r y*w a x r t + β a x r y*β a x r t*y =
      Bridge.step a x r y := by
  have hh := first (a := a) (r := r) hx.le ht
  have hs := second (a := a) (r := r) hx.le hy
  rw [← sensitivity hx.le hy]
  unfold z w at *
  linear_combination k a x r y * hh - (a-β a x r t)*hs

theorem nested_zero (hx : 0 < x) (i n : ℕ) (d : ℝ) :
    stream.map (fun ω => d*raw S x i n ω) = gaussianReal 0 (d^2*window S i n x).toNNReal := by
  change stream.map ((fun t => d*t) ∘ raw S x i n) = _
  rw [← Measure.map_map (by fun_prop) (raw_meas ..),raw_law S hx,gaussianReal_map_const_mul]
  simp [Real.toNNReal_mul (sq_nonneg d)]
  congr 2
  ext
  simp [sq_nonneg]

assert_kernel_only nested_energy
assert_kernel_only nested_zero
end TetraStereo.Engine.RingSaddle.Vary
