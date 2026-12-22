import TetraStereo.Engine.RingRotorSplitBiasNewPair
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Likelihood and score in the augmented observation experiment -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x y : ℝ}

theorem Process.pair_density (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y) :
    P.pairLaw y = (P.pairLaw x).withDensity (fun p => ENNReal.ofReal (pairWeight x y p)) := by
  rcases le_total x y with h|h
  · exact P.pair_increasing hx h
  rw [P.pair_increasing hy h,← withDensity_mul _ (pairWeight_meas y x).ennreal_ofReal
    (pairWeight_meas x y).ennreal_ofReal]
  have he : (fun p => ENNReal.ofReal (pairWeight y x p)) *
      (fun p => ENNReal.ofReal (pairWeight x y p)) = 1 := by
    funext p
    rw [Pi.mul_apply,← ENNReal.ofReal_mul (pairWeight_pos hy hx _).le]
    suffices pairWeight y x p * pairWeight x y p = 1 by rw [this,ENNReal.ofReal_one,Pi.one_apply]
    unfold pairWeight changeTerm
    rw [mul_mul_mul_comm,← exp_add,show
      -((x-y)*pairOffset p+(x^2-y^2)/2*p.2)+ -((y-x)*pairOffset p+(y^2-x^2)/2*p.2) = 0 by ring,
      exp_zero,mul_one]
    field_simp
  rw [he,withDensity_one]

def combined (x : ℝ) (ω : BrownianPath) := observedOffset ω + x*minimumTime ω

theorem pair_derivative (hx : 0 < x) (hy : 0 < y) (p : PairObs) :
    HasDerivAt (fun u => log (pairWeight x u p)) (1/y - (pairOffset p + y*p.2)) y := by
  let f := fun u => -((u-x)*pairOffset p+(u^2-x^2)/2*p.2)
  have hf : HasDerivAt f (-(pairOffset p+y*p.2)) y := by
    convert (((((hasDerivAt_id' y).sub_const x).mul_const (pairOffset p)).add
      (((((hasDerivAt_id' y).pow 2).sub_const (x^2)).div_const 2).mul_const p.2)).neg) using 1
    ring
  have hu := (((hasDerivAt_id' y).div_const x).mul hf.exp).log
    (show y/x*exp (f y) ≠ 0 by positivity)
  convert hu using 1
  simp only [Pi.mul_apply]
  field_simp
  ring

def scoreView (x : ℝ) (p : PairObs) := pairOffset p + x*p.2

theorem Process.combined_lap (P : Process μ ℱ B) (hx : 0 < x) (hs : 0 < s) :
    (∫ ω, exp (-(s*combined x ω)) ∂P.law x) =
      2*x/(x+√(x^2+2*(s*x))+s) := by
  rw [← P.minimum_joint hx (mul_pos hs hx) hs.le]
  apply integral_congr_ae
  filter_upwards [P.offset_eq hx] with ω hw
  rw [combined,hw]
  congr 2
  ring

assert_kernel_only Process.pair_density
assert_kernel_only pair_derivative
assert_kernel_only Process.combined_lap
end TetraStereo.Engine.RingSaddle.Wiener
