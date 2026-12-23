import TetraStereo.Engine.RingRotorSplitMatrixAnchorLimit
import TetraStereo.Engine.RingRotorSplitLadderUnit

/-! # Actual common-bath panel, with finite or infinite horizon -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor

open Launch (normal)
open Launch.FiniteShift (standard)
variable {ι : Type} [Fintype ι]

open Spectral
open Launch (stream bath Bath)
open Inverse (Pair infoAt record info_pos record_pos)
open TetraStereo.Engine.RingSaddle.Profile (energy)

inductive Horizon
  | finite (p : Pair) (xs : List Pair)
  | infinite (S : ℕ → Pair) (k : ℕ)

namespace Horizon

def source : Horizon → Measure Bath
  | finite p xs => bath (p::xs).length
  | infinite _ _ => stream

instance prob (H : Horizon) : IsProbabilityMeasure H.source := by
  cases H <;> unfold source <;> infer_instance

def info : Horizon → ℝ → ℝ
  | finite p xs => record (p::xs)
  | infinite S k => infoAt S k

def Z : Horizon → ℝ → Bath → ℝ
  | finite p xs => normalized (p::xs)
  | infinite S k => entire S k

@[fun_prop] theorem meas (H : Horizon) (s : ℝ) : Measurable (H.Z s) := by
  cases H
  · exact normalized_meas _ _
  · exact entire_meas _ _ _

def panel (H : Horizon) (s : ι → ℝ) : ProbabilityMeasure (ι → ℝ) :=
  ⟨H.source.map (fun ω i => H.Z (s i) ω), Measure.isProbabilityMeasure_map
    (measurable_pi_lambda _ fun i => H.meas (s i)).aemeasurable⟩

def height (H : Horizon) := energy H.info

def corr (H : Horizon) (s t : ℝ) :=
  Spectral.mix (t-s) (H.height t-H.height s)

theorem corr_self (H : Horizon) (s : ℝ) : H.corr s s = 1 := by
  norm_num [corr,Spectral.mix]

theorem positive (H : Horizon) (s : ℝ) : 0 < H.info (noise s) := by
  cases H
  · exact record_pos _ _ _ (noise_pos _)
  · exact info_pos _ _ _ (noise_pos _)

theorem ratio (H : Horizon) (s t : ℝ) :
    kernel H.info s t / (√(H.info (noise s))*√(H.info (noise t))) = H.corr s t := by
  have hi := H.positive s
  have hj := H.positive t
  have hp := Real.sqrt_pos.mpr hi
  have hq := Real.sqrt_pos.mpr hj
  have he (x : ℝ) : H.height x = log (√(H.info (noise x))) :=
    (log_sqrt (H.positive x).le).symm
  have hh : exp (s-t) = amplitude t / amplitude s := by
    rw [show s-t = -t- -s by ring,exp_sub]; rfl
  rw [corr,Spectral.mix,neg_sub t s,neg_sub,show -(t-s-(H.height t-H.height s)) =
      s-t+(H.height t-H.height s) by ring,exp_add,hh,exp_sub,exp_sub,
      he,he,exp_log hp,exp_log hq,kernel]
  have hu : 0 < amplitude s := exp_pos _
  have hv : 0 < amplitude t := exp_pos _
  field_simp
  simp only [Real.sq_sqrt hi.le, Real.sq_sqrt hj.le]

theorem corr_symm (H : Horizon) (s t : ℝ) : H.corr s t = H.corr t s := by
  rw [← ratio, ← ratio, kernel,kernel]
  ring

assert_kernel_only ratio
assert_kernel_only corr_symm
end Horizon
end TetraStereo.Engine.RingSaddle.Vary.Anchor
