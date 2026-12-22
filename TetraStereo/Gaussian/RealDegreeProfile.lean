import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-!
# Graviterra — the right derivative of a real column profile

The right derivative is an increasing right-continuous function, bounded
between zero and one. It vanishes strictly below one, leaving room for an
atom at one. Its Stieltjes measure is therefore a subprobability.
-/

noncomputable section
namespace Graviterra.RealDegree

open Set Filter Function MeasureTheory
open scoped Topology

structure Profile (f : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ univ f
  mono : Monotone f
  bound : ∀ x y, x ≤ y → f y - f x ≤ y - x
  vanish : ∀ x, x ≤ 1 → f x = 0

def right (f : ℝ → ℝ) (x : ℝ) := derivWithin f (Ioi x) x

namespace Profile
variable {f : ℝ → ℝ} (h : Profile f)
include h

theorem continuous : Continuous f := by
  suffices LipschitzWith 1 f from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total x y with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr (h.mono e)),abs_of_nonpos (sub_nonpos.mpr e),
      neg_sub,neg_sub]
    exact h.bound _ _ e
  rw [abs_of_nonneg (sub_nonneg.mpr (h.mono e)),abs_of_nonneg (sub_nonneg.mpr e)]
  exact h.bound _ _ e

theorem increasing : Monotone (right f) :=
  fun _ _ e => h.convex.monotoneOn_rightDeriv (by simp) (by simp) e

theorem derivative (x : ℝ) : HasDerivWithinAt f (right f x) (Ioi x) x :=
  h.convex.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

theorem slopes (x : ℝ) : Tendsto (slope f x) (𝓝[>] x) (𝓝 (right f x)) :=
  (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (h.derivative x)

theorem secant {x y : ℝ} (e : x < y) : right f x ≤ slope f x y :=
  h.convex.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ _) e

def cdf : StieltjesFunction ℝ := h.increasing.stieltjesFunction

/-- A fixed longer secant bounds the derivative at nearby points on the
right. Then let its own endpoint decrease to the point under study. -/
theorem cdf_eq (x : ℝ) : h.cdf x = right f x := by
  refine le_antisymm ?_ (h.increasing.le_rightLim le_rfl)
  apply ge_of_tendsto (h.slopes x)
  filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
  have t : Tendsto (fun z => slope f z y) (𝓝[>] x) (𝓝 (slope f x y)) := by
    simp only [slope_def_field]
    exact ((tendsto_const_nhds.sub (h.continuous.tendsto x)).div
      (tendsto_const_nhds.sub tendsto_id) (sub_ne_zero.mpr hy.ne')).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)]
    with z (xz : x < z) (zy : z < y)
  exact (h.increasing.rightLim_le xz).trans (h.secant zy)

theorem nonneg (x : ℝ) : 0 ≤ h.cdf x := by
  rw [h.cdf_eq]
  apply ge_of_tendsto (h.slopes x)
  filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (h.mono hy.le)) (sub_nonneg.mpr hy.le)

theorem upper (x : ℝ) : h.cdf x ≤ 1 := by
  rw [h.cdf_eq]
  have e := lt_add_one x
  refine (h.secant e).trans ?_
  rw [slope_def_field,div_le_one (sub_pos.mpr e)]
  exact h.bound _ _ e.le

theorem zero {x : ℝ} (e : x < 1) : h.cdf x = 0 := by
  refine le_antisymm ?_ (h.nonneg x)
  rw [h.cdf_eq]
  refine (h.secant e).trans ?_
  rw [slope_def_field,h.vanish 1 le_rfl,h.vanish x e.le,sub_self,zero_div]

theorem bottom : Tendsto h.cdf atBot (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_lt_atBot 1).mono (fun _ e => (h.zero e).symm))

theorem support : h.cdf.measure (Iio 1) = 0 := by
  have t : Tendsto h.cdf (𝓝[<] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x (e : x < 1) using (h.zero e).symm)
  rw [h.cdf.measure_Iio h.bottom,tendsto_nhds_unique (h.cdf.mono.tendsto_leftLim 1) t,
    sub_self,ENNReal.ofReal_zero]

theorem total : h.cdf.measure univ ≤ 1 := by
  have t := tendsto_atTop_ciSup h.cdf.mono (show BddAbove (range h.cdf) from
    ⟨1,by rintro _ ⟨x,rfl⟩; exact h.upper x⟩)
  rw [h.cdf.measure_univ h.bottom t,sub_zero,ENNReal.ofReal_le_one]
  exact ciSup_le h.upper

theorem distribution (x : ℝ) : h.cdf.measure.real (Iic x) = right f x := by
  rw [measureReal_def,h.cdf.measure_Iic h.bottom,sub_zero,ENNReal.toReal_ofReal (h.nonneg x),
    h.cdf_eq]

#print axioms cdf_eq
#print axioms support
#print axioms total
#print axioms distribution

end Profile
end Graviterra.RealDegree
end
