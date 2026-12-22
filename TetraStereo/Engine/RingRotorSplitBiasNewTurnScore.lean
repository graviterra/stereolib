import TetraStereo.Engine.RingRotorSplitBiasNewMeanLoss
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # First and second derivative of one log factor -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c d a x : ℝ}
open SplitTime

def turnScore (r x : ℝ) := 1/x - r * Fisher.c (x*r)

theorem turnScore_norm (hx : 0 < x) (hr : 0 < a) : ‖turnScore a x‖ ≤ x * a^2 := by
  have hy := mul_pos hx hr
  have hh := Fisher.xc_ge hy
  have hu := (turnLoss_bounds hx hr).1
  have hd := mul_pow (x*a) (Fisher.c (x*a)) 2
  rw [Fisher.c_sq hy] at hd
  unfold turnLoss at hu
  have he : x*a * Fisher.c (x*a) ≤ 1+(x*a)^2 := by
    nlinarith only [hd,hu,sq_nonneg (x*a*Fisher.c (x*a)-1),sq_nonneg (x*a)]
  rw [turnScore,norm_eq_abs,abs_le]
  constructor
  · field_simp
    linarith only [he]
  · field_simp
    linarith only [hh,sq_nonneg (x*a)]

theorem turnLoss_norm (hx : 0 < x) (hr : 0 < a) :
    ‖-turnLoss x a / x^2‖ ≤ a^2 := by
  have hu := turnLoss_bounds hx hr
  rw [norm_div,norm_neg,Real.norm_of_nonneg hu.1,Real.norm_of_nonneg (sq_nonneg _),
    div_le_iff₀ (sq_pos_of_pos hx)]
  exact hu.2.trans_eq (by ring)

theorem turnFactor_derivative (hx : 0 < x) (hr : 0 < a) :
    HasDerivAt (fun u => log (rangeFactor u a)) (turnScore a x) x := by
  have hy := mul_pos hx hr
  have hs := sinh_pos_iff.mpr hy
  have hg := (hasDerivAt_id' x).mul_const a
  have hd : HasDerivAt (fun u => sinh (u*a)) (cosh (x*a) * (1*a)) x :=
    hg.sinh
  have hf := (hg.div hd hs.ne').log (div_pos hy hs).ne'
  have hh : HasDerivAt (fun u => log (u*a / sinh (u*a))) (turnScore a x) x := by
    convert hf using 1
    simp only [Pi.div_apply]
    unfold turnScore Fisher.c
    field_simp
  apply hh.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with u hu
  rw [rangeFactor_of_pos hu hr]

theorem turnScore_derivative (hx : 0 < x) (hr : 0 < a) :
    HasDerivAt (turnScore a) (-turnLoss x a / x^2) x := by
  have hf := (hasDerivAt_id' x).mul_const a
  have hh := ((Fisher.deriv_c (mul_pos hx hr)).comp x hf).const_mul a
  convert ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx.ne').sub hh using 1
  unfold turnLoss
  field_simp
  ring

assert_kernel_only turnFactor_derivative
assert_kernel_only turnScore_derivative
end TetraStereo.Engine.RingSaddle.Wiener
