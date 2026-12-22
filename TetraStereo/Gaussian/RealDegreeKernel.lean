import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Graviterra — recovering a measure from its positive-part transform

Right increments of each integrand, divided by the step, lie in [0,1].
Their pointwise limit includes the atom at the base of the increment.
Dominated convergence therefore recovers the closed left ray.
-/

noncomputable section
namespace Graviterra.RealDegree

open Set Filter MeasureTheory
open scoped Topology

def hinge (x d : ℝ) := max (x-d) 0

def transform (μ : Measure ℝ) (x : ℝ) := ∫ d, hinge x d ∂μ

structure Represents (μ : Measure ℝ) (f : ℝ → ℝ) : Prop where
  support : μ (Iio 1) = 0
  total : μ univ ≤ 1
  formula : ∀ x, f x = ∫ d, max (x-d) 0 ∂μ

variable {μ : Measure ℝ} {f : ℝ → ℝ}

theorem Represents.finite (r : Represents μ f) : IsFiniteMeasure μ :=
  ⟨r.total.trans_lt ENNReal.one_lt_top⟩

theorem supported (s : μ (Iio 1) = 0) : ∀ᵐ d ∂μ, 1 ≤ d := by
  rw [ae_iff]
  simpa only [not_le] using s

theorem hinge_continuous (x : ℝ) : Continuous (hinge x) :=
  (continuous_const.sub continuous_id).max continuous_const

theorem difference {x y : ℝ} (h : x ≤ y) (d : ℝ) :
    0 ≤ hinge y d - hinge x d ∧ hinge y d - hinge x d ≤ y-x := by
  unfold hinge
  constructor
  · exact sub_nonneg.mpr (max_le_max (sub_le_sub_right h d) le_rfl)
  apply sub_le_iff_le_add.mpr
  exact max_le (by linarith only [le_max_left (x-d) 0])
    (add_nonneg (sub_nonneg.mpr h) (le_max_right _ _))

theorem zero (s : μ (Iio 1) = 0) {x : ℝ} (hx : x ≤ 1) : transform μ x = 0 := by
  unfold transform
  refine (integral_congr_ae (g := fun _ => 0) ?_).trans (integral_zero _ _)
  filter_upwards [supported s] with d hd using max_eq_right (sub_nonpos.mpr (hx.trans hd))

theorem quotient_limit (x d : ℝ) :
    Tendsto (fun y => (hinge y d - hinge x d) / (y-x)) (𝓝[>] x)
      (𝓝 ((Iic x).indicator (1 : ℝ → ℝ) d)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases h : d ≤ x
  · filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    rw [Set.indicator_of_mem (show d ∈ Iic x from h),Pi.one_apply,hinge,hinge,
      max_eq_left (sub_nonneg.mpr (h.trans hy.le)),max_eq_left (sub_nonneg.mpr h),
      sub_sub_sub_cancel_right,div_self (sub_ne_zero.mpr hy.ne')]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge h))]
    with y (hy : y < d)
  rw [Set.indicator_of_notMem (show d ∉ Iic x from h),hinge,hinge,
    max_eq_right (sub_nonpos.mpr hy.le),max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),
    sub_zero,zero_div]

variable [IsFiniteMeasure μ] (s : μ (Iio 1) = 0)
include s

theorem integrable (x : ℝ) : Integrable (hinge x) μ := by
  apply (integrable_const (hinge x 1)).mono' (hinge_continuous x).aestronglyMeasurable
  filter_upwards [supported s] with d hd
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ hinge x d from le_max_right _ _)]
  exact max_le_max (sub_le_sub_left hd x) le_rfl

theorem continuous : Continuous (transform μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_integral_filter_of_dominated_convergence (F := hinge) (f := hinge x)
    (fun _ => hinge (x+1) 1) (Eventually.of_forall fun y =>
      (hinge_continuous y).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [gt_mem_nhds (lt_add_one x)] with y hy
    filter_upwards [supported s] with d hd
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ hinge y d from le_max_right _ _)]
    exact max_le_max (sub_le_sub hy.le hd) le_rfl
  exact Eventually.of_forall fun d =>
    ((continuous_id.sub continuous_const).max continuous_const).tendsto x

theorem derivative (x : ℝ) :
    HasDerivWithinAt (transform μ) (μ.real (Iic x)) (Ioi x) x := by
  let q := fun (y d : ℝ) => (hinge y d - hinge x d) / (y-x)
  have t : Tendsto (fun y => ∫ d, q y d ∂μ) (𝓝[>] x)
      (𝓝 (∫ d, (Iic x).indicator (1 : ℝ → ℝ) d ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const _) (Eventually.of_forall (quotient_limit x))
    · exact Eventually.of_forall fun y =>
        (((hinge_continuous y).sub (hinge_continuous x)).div_const _).aestronglyMeasurable
    filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    refine Eventually.of_forall fun d => ?_
    obtain ⟨a,b⟩ := difference hy.le d
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg a (sub_nonneg.mpr hy.le))]
    exact (div_le_one (sub_pos.mpr hy)).mpr b
  rw [integral_indicator_one measurableSet_Iic] at t
  apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mpr
  apply t.congr'
  refine Eventually.of_forall fun y => ?_
  rw [slope_def_field]
  unfold q transform
  simp only [integral_div,integral_sub (integrable s y) (integrable s x)]

#print axioms zero
#print axioms quotient_limit
#print axioms integrable
#print axioms continuous
#print axioms derivative

end Graviterra.RealDegree
end
