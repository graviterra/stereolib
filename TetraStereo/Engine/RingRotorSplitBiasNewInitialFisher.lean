import TetraStereo.Engine.RingRotorSplitBiasNewInitialPath

/-! # Exact Fisher information in the entire path through the first ultimate minimum -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

theorem minimumPath_derivative (hx : 0 < x) (hy : 0 < y) (ω : BrownianPath) :
    HasDerivAt (fun u => log (minimumPathWeight x u ω))
      (1/y - (readDepth ω + y*readFirst ω)) y := by
  let f := fun u => -((u-x)*readDepth ω+(u^2-x^2)/2*readFirst ω)
  have hf : HasDerivAt f (-(readDepth ω+y*readFirst ω)) y := by
    convert (((((hasDerivAt_id' y).sub_const x).mul_const (readDepth ω)).add
      (((((hasDerivAt_id' y).pow 2).sub_const (x^2)).div_const 2).mul_const
        (readFirst ω))).neg) using 1
    ring
  have hu := (((hasDerivAt_id' y).div_const x).mul hf.exp).log
    (show y/x*exp (f y) ≠ 0 by positivity)
  convert hu using 1
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem Process.minimumPath_score (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ ω, f (deriv (fun u => log (minimumPathWeight x u ω)) y) ∂P.minimumPathLaw y) =
      ∫ p, f (deriv (fun u => log (pairWeight x u p)) y) ∂P.pairLaw y := by
  let g := fun p : ℝ × ℝ => f (1/y-(p.1+y*p.2))
  have hg : Measurable g := hf.comp (measurable_const.sub (measurable_fst.add
    (measurable_const.mul measurable_snd)))
  have he := congrArg (fun ν : Measure (ℝ × ℝ) => ∫ p, g p ∂ν) (P.minimumPath_read hy)
  dsimp only at he
  rw [integral_map readStopped_meas.aemeasurable hg.aestronglyMeasurable,
    integral_map pairRestrict_meas.aemeasurable hg.aestronglyMeasurable] at he
  simp_rw [(minimumPath_derivative hx hy _).deriv,pair_score hx hy]
  exact he

theorem Process.minimumPath_centered (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y) :
    (∫ ω, deriv (fun u => log (minimumPathWeight x u ω)) y ∂P.minimumPathLaw y) = 0 :=
  (P.minimumPath_score hx hy (f := fun z => z) measurable_id).trans (P.pair_centered hx hy)

theorem Process.minimumPath_fisher (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y) :
    (∫ ω, (deriv (fun u => log (minimumPathWeight x u ω)) y)^2 ∂P.minimumPathLaw y) =
      3/(2*y^2) :=
  (P.minimumPath_score hx hy (f := fun z => z^2) (measurable_id.pow_const 2)).trans
    (P.pair_fisher hx hy)

assert_kernel_only minimumPath_derivative
assert_kernel_only Process.minimumPath_centered
assert_kernel_only Process.minimumPath_fisher
end TetraStereo.Engine.RingSaddle.Wiener
