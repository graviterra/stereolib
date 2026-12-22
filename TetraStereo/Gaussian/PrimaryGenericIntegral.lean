import TetraStereo.Gaussian.PrimaryGeneric
import TetraStereo.Gaussian.PrimarySpecialize
import TetraStereo.Gaussian.PrimaryDensities

/-!
# Graviterra — integrating the residual contribution for varying profiles

Use as R the old ranks after restriction to the generic carrier, so the
second restriction has factor one. Only old ordinary specializations
must have the prescribed integral. Their cofinite limits identify the
actual new kernel and image ranks on the generic carrier. No local
generic profile or convergence in a uniform norm is assumed.
-/

noncomputable section
namespace Graviterra.Primary.Chain
open MeasureTheory Filter Topology Polynomial
variable {Ω K V W : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {A J : V →ₗ[K] W} {Z G : Submodule K V}
  {T : Module.End K V} {R : Ranks A J}

def scalarNullity (R : Ranks A J) (Z : Submodule K V) (a : K) :=
  R.inputs 0 (part A J Z (X - C a) 0)

structure Chamber (R : Ranks A J) (Z : Submodule K V) (w : Density μ) where
  point : Ω → Ranks A J
  ok : ∀ x, (point x).good Z
  cap : ℝ
  bounds : ∀ a x, 0 ≤ scalarNullity (point x) Z a ∧ scalarNullity (point x) Z a ≤ cap
  measurable : ∀ a, Measurable (fun x => scalarNullity (point x) Z a)
  dimension : R.r Z = ∫ x, w.val x * (point x).r Z ∂μ
  integrable : Integrable (fun x => w.val x * (point x).r Z) μ
  scalar : ∀ a, scalarNullity R Z a = ∫ x, w.val x * scalarNullity (point x) Z a ∂μ

namespace Chamber
variable {w : Density μ} (C : Chamber R Z w)
  (a : ℕ → K) (ha : Function.Injective a)
include ha

theorem local_limit (x : Ω) :
    Tendsto (fun n => scalarNullity (C.point x) Z (a n)) atTop
      (𝓝 ((C.point x).generic Z)) :=
  ((C.point x).linear_limit (C.ok x)).comp (ha.tendsto_cofinite.mono_left atTop_le_cofinite)

theorem measurable_generic : Measurable (fun x => (C.point x).generic Z) :=
  measurable_of_tendsto_metrizable (fun n => C.measurable (a n))
    (tendsto_pi_nhds.mpr (C.local_limit a ha))

theorem int_generic : Integrable (fun x => w.val x * (C.point x).generic Z) μ := by
  apply w.weighted (M := C.cap) (C.measurable_generic a ha)
  intro x
  exact ⟨ge_of_tendsto (C.local_limit a ha x) (Eventually.of_forall
    fun n => (C.bounds (a n) x).1),le_of_tendsto (C.local_limit a ha x)
      (Eventually.of_forall fun n => (C.bounds (a n) x).2)⟩

theorem generic_integral (ok : R.good Z) :
    R.generic Z = ∫ x, w.val x * (C.point x).generic Z ∂μ := by
  have limit : Tendsto (fun n => scalarNullity R Z (a n)) atTop (𝓝 (R.generic Z)) :=
    (R.linear_limit ok).comp (ha.tendsto_cofinite.mono_left atTop_le_cofinite)
  apply tendsto_nhds_unique limit
  simp_rw [C.scalar]
  apply tendsto_integral_of_dominated_convergence (fun x => w.val x * C.cap)
  · exact fun n => (w.meas.mul (C.measurable (a n))).aestronglyMeasurable
  · exact w.int.mul_const _
  · intro n
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (w.nonneg x) (C.bounds (a n) x).1)]
    exact mul_le_mul_of_nonneg_left (C.bounds (a n) x).2 (w.nonneg x)
  exact Eventually.of_forall fun x => (C.local_limit a ha x).const_mul (w.val x)

theorem kernel (D : Residual R Z G T 1) :
    R.r (roots A J T (Z ⊓ G)) = ∫ x, w.val x * (C.point x).generic Z ∂μ := by
  rw [D.kernel_rank,one_mul,C.generic_integral a ha D.ok]

theorem image_rank (D : Residual R Z G T 1) :
    R.u ((Z ⊓ G).map (tested A J T)) =
      ∫ x, w.val x * ((C.point x).r Z - (C.point x).generic Z) ∂μ := by
  simp_rw [mul_sub]
  rw [integral_sub C.integrable (C.int_generic a ha),← C.dimension,
      ← C.generic_integral a ha D.ok,D.image_rank,one_mul]

end Chamber
end Graviterra.Primary.Chain

#print axioms Graviterra.Primary.Chain.Chamber.measurable_generic
#print axioms Graviterra.Primary.Chain.Chamber.kernel
#print axioms Graviterra.Primary.Chain.Chamber.image_rank
