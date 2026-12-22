import TetraStereo.Engine.RingRotorSplitBiasNewReference

/-! # Quadratic mean limits do not depend on the positive reference drift -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

variable {b : ℝ} {ω : BrownianPath}


variable {c : ℝ}

omit [IsProbabilityMeasure μ] in
theorem Process.reading_sq (P : Process μ ℱ B) (b c : ℝ) (v : CurveReadout) :
    P.rootReading b c v ^ 2 = ((P.curveLaw c).rnDeriv (P.curveLaw b) v).toReal :=
  sq_sqrt ENNReal.toReal_nonneg

theorem Process.slope_mem (P : Process μ ℱ B) (hb : 0 < b) (hx : 0 < x) :
    MemLp (P.rootDerivative b x) 2 (P.curveLaw b) := by
  apply (memLp_two_iff_integrable_sq (P.rootDerivative_meas b x).aestronglyMeasurable).mpr
  have hh := (P.rootDerivative_mem hx le_rfl).integrable_sq
  refine ((integrable_rnDeriv_smul_iff (P.curve_ac hb hx)).mpr hh).congr ?_
  filter_upwards [P.rootDerivative_change hb hx hx] with v he
  rw [smul_eq_mul,he,mul_pow,P.reading_sq]

theorem Process.remainder_change (P : Process μ ℱ B)
    (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    (∫ v, P.squaredRemainder b x y v ∂P.curveLaw b) =
      ∫ v, P.squaredRemainder c x y v ∂P.curveLaw c := by
  refine (integral_congr_ae ?_).trans (integral_rnDeriv_smul (P.curve_ac hb hc))
  filter_upwards [P.rootDerivative_change hb hc hx,P.rootReading_change b hc hx,
    P.rootReading_change b hc hy] with v hd he hf
  rw [squaredRemainder,hd,he,hf,smul_eq_mul,← P.reading_sq,squaredRemainder]
  ring

theorem Process.curve_dqm_all (P : Process μ ℱ B) (hb : 0 < b) (hx : 0 < x) :
    Tendsto (fun y => ∫ v, P.squaredRemainder b x y v ∂P.curveLaw b) (𝓝[≠] x) (𝓝 0) := by
  refine (P.curve_dqm (half_pos hx) (half_lt_self hx)).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx)] with y hy
  exact (P.remainder_change hb (half_pos hx) hx hy).symm

assert_kernel_only Process.slope_mem
assert_kernel_only Process.curve_dqm_all
end TetraStereo.Engine.RingSaddle.Wiener
