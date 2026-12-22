import TetraStereo.Engine.RingRotorSplitBiasNewRemainder
import Mathlib.MeasureTheory.Function.L2Space

/-! # Differentiation in the observed Hilbert space -/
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


def Process.rootVector (P : Process μ ℱ B) (b x : ℝ) : Lp ℝ 2 (P.curveLaw b) :=
  (P.rootReading_mem b x).toLp (P.rootReading b x)

def Process.rootTangent (P : Process μ ℱ B) (hb : 0 < b) (hx : b ≤ x) :
    Lp ℝ 2 (P.curveLaw b) :=
  (P.rootDerivative_mem hb hx).toLp (P.rootDerivative b x)

theorem Process.norm_remainder (P : Process μ ℱ B) (hb : 0 < b) (hx : b ≤ x) (y : ℝ) :
    ‖slope (P.rootVector b) x y - P.rootTangent hb hx‖^2 =
      ∫ v, P.squaredRemainder b x y v ∂P.curveLaw b := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,slope_def_module]
  let f := (y-x)⁻¹ • (P.rootVector b y - P.rootVector b x)
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f (P.rootTangent hb hx),
    Lp.coeFn_smul (y-x)⁻¹ (P.rootVector b y - P.rootVector b x),
    Lp.coeFn_sub (P.rootVector b y) (P.rootVector b x),
    (P.rootReading_mem b y).coeFn_toLp,(P.rootReading_mem b x).coeFn_toLp,
    (P.rootDerivative_mem hb hx).coeFn_toLp] with v hf hg hu hy h₀ ht
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,hf,Pi.sub_apply]
  unfold f
  rw [hg,Pi.smul_apply,hu,Pi.sub_apply]
  unfold rootVector rootTangent
  rw [hy,h₀,ht,smul_eq_mul,squaredRemainder,div_eq_inv_mul]

/-- The derivative in the norm of L²(P_b) of the square root of the
actual observed Radon–Nikodym density, at all x>b>0. -/
theorem Process.curve_root_derivative (P : Process μ ℱ B) (hb : 0 < b) (hx : b < x) :
    HasDerivAt (P.rootVector b) (P.rootTangent hb hx.le) x := by
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  have h := (P.curve_dqm hb hx).sqrt
  simp only [sqrt_zero] at h
  refine h.congr fun y => ?_
  rw [← P.norm_remainder hb hx.le y,sqrt_sq (norm_nonneg _)]

assert_kernel_only Process.norm_remainder
assert_kernel_only Process.curve_root_derivative
end TetraStereo.Engine.RingSaddle.Wiener
