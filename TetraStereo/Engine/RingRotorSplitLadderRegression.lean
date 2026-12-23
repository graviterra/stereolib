import TetraStereo.Engine.RingRotorSplitLadderCombined

/-! # A launch-independent statistic of the observed infinite record
At each amplitude the subsequence depends only on that amplitude and the schedule.
All launches share one exceptional null set. -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary
open Inverse (Pair infoAt info_pos)
open Launch (Bath stream)
open Spectral
open TetraStereo.Engine.RingSaddle.Profile (energy)
variable (S : ℕ → Pair) (i : ℕ)

open Inverse (segment window segment_record)
open Launch (rest Record)
def observed (x : ℝ) (j : ℕ) (d : ℝ) (ω : Bath) (n : ℕ) :=
  read x (segment S j (n+1)) d ω n

theorem observed_meas (x d : ℝ) : Measurable (observed S x i d) :=
  measurable_pi_lambda _ fun n => (measurable_pi_apply n).comp (read_meas x _ d)

theorem score_observed {x : ℝ} (hx : 0 < x) (n : ℕ) (d : ℝ) (ω : Bath) :
    score x (segment S i n) (observed S x i d ω) = window S i n x * d + raw S x i n ω := by
  rw [raw, ← segment_record, ← score_read hx]
  induction n generalizing i d ω with
  | zero => rfl
  | succ n ih =>
    have he : observed S x i d ω 0 = ((S i).u+(S i).v)*d + (ω 0).1 + √x*(ω 0).2 := by
      rfl
    have ht : rest (observed S x i d ω) =
        observed S x (i+1) ((S i).v*d+(ω 0).1) (rest ω) := by
      rfl
    simp only [Inverse.segment,score,read,he,ht,ih]
    rfl

def levels (t : ℝ) := (approx_limit S i t).choose
def regression (t : ℝ) (y : Record) :=
  limsup (fun n => score (noise t) (segment S i (levels S i t n + 1)) y /
    infoAt S i (noise t)) atTop

theorem regression_meas (t : ℝ) : Measurable (regression S i t) :=
  Measurable.limsup fun _ => (score_meas ..).div_const _

theorem regression_eq (t : ℝ) :
    ∀ᵐ ω ∂stream, ∀ d : ℝ, regression S i t (observed S (noise t) i d ω) =
      d + fullPath S i ω t / √(infoAt S i (noise t)) := by
  have h := (approx_limit S i t).choose_spec
  have ht := (Inverse.converges S i (noise_pos t)).comp
    ((tendsto_add_atTop_nat 1).comp h.1)
  have hp := info_pos S i _ (noise_pos t)
  filter_upwards [h.2] with ω hw
  intro d
  apply Tendsto.limsup_eq
  have hr := (((ht.mul_const d).div_const (infoAt S i (noise t))).add (hw.div_const √(infoAt S i (noise t))))
  have h0 := mul_div_cancel_left₀ d hp.ne'
  rw [h0] at hr
  refine hr.congr fun n => ?_
  simp only [Function.comp_apply, score_observed S i (noise_pos t), levels, add_div,
    div_div, ← sq, Real.sq_sqrt hp.le]

assert_kernel_only regression_eq
end TetraStereo.Engine.RingSaddle.Vary
