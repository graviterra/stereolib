import TetraStereo.Engine.RingRotorSplitLadderDifference
import Mathlib.MeasureTheory.Function.L2Space

/-! # Mean-square completion on the original stream, at every positive variance -/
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

theorem raw_lp (hx : 0 < x) (i n : ℕ) : MemLp (raw S x i n) 2 stream :=
  (Wiener.moments (raw_meas ..) ((window_regular S i n).1 _ hx) (raw_law S hx i n)).1

def rawVector (hx : 0 < x) (i n : ℕ) : Lp ℝ 2 stream := (raw_lp S hx i n).toLp _

theorem raw_diff {m n : ℕ} (hx : 0 < x) (i : ℕ) (h : n ≤ m) :
    dist (rawVector S hx i m) (rawVector S hx i n) ^ 2 =
      window S i m x - window S i n x := by
  have hv := sub_nonneg.mpr (window_mono S i hx h)
  have he : stream.map (fun ω => raw S x i m ω - raw S x i n ω) =
      gaussianReal 0 (window S i m x - window S i n x).toNNReal := by
    have hh := nested_law S hx i n m h (-1) 1
    rw [show bilinear (-1) 1 (window S i n x) (window S i m x) =
      window S i m x - window S i n x by unfold bilinear; ring] at hh
    simpa only [neg_one_mul,one_mul,sub_eq_neg_add] using hh
  have hm := (Wiener.moments ((raw_meas ..).sub (raw_meas ..)) hv he).2.2
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def,← hm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (rawVector S hx i m) (rawVector S hx i n),
    (raw_lp S hx i m).coeFn_toLp,(raw_lp S hx i n).coeFn_toLp] with ω hh hm' hn'
  rw [hh,Pi.sub_apply,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  unfold rawVector
  rw [hm',hn']

theorem raw_cauchy (hx : 0 < x) (i : ℕ) : CauchySeq (rawVector S hx i) := by
  rw [Metric.cauchySeq_iff']
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp (Inverse.converges S i hx).cauchySeq
    (ε^2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have h := hN n hn
  rw [Real.dist_eq,← raw_diff S hx i hn,abs_of_nonneg (sq_nonneg _)] at h
  exact lt_of_pow_lt_pow_left₀ 2 he.le h

def fullVector (hx : 0 < x) (i : ℕ) : Lp ℝ 2 stream :=
  (cauchySeq_tendsto_of_complete (raw_cauchy S hx i)).choose

theorem mean_square (hx : 0 < x) (i : ℕ) :
    Tendsto (rawVector S hx i) atTop (𝓝 (fullVector S hx i)) :=
  (cauchySeq_tendsto_of_complete (raw_cauchy S hx i)).choose_spec

theorem exact_loss (hx : 0 < x) (i n : ℕ) :
    dist (fullVector S hx i) (rawVector S hx i n) ^ 2 = infoAt S i x - window S i n x := by
  refine tendsto_nhds_unique_of_eventuallyEq (((mean_square S hx i).dist
    (tendsto_const_nhds (x := rawVector S hx i n))).pow 2)
    ((Inverse.converges S i hx).sub_const (window S i n x)) ?_
  exact (eventually_ge_atTop n).mono fun _ h => raw_diff S hx i h

assert_kernel_only mean_square
assert_kernel_only exact_loss
end TetraStereo.Engine.RingSaddle.Vary
