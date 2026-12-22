import TetraStereo.Engine.RingRotorSplitBiasNewRefShift

/-! # Norm differentiability at positive drift with any positive reference -/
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

def Process.observedTangent (P : Process μ ℱ B) (hb : 0 < b) (hx : 0 < x) :
    Lp ℝ 2 (P.curveLaw b) :=
  (P.slope_mem hb hx).toLp (P.rootDerivative b x)

theorem Process.observed_norm_remainder (P : Process μ ℱ B) (hb : 0 < b) (hx : 0 < x) (y : ℝ) :
    ‖slope (P.rootVector b) x y - P.observedTangent hb hx‖^2 =
      ∫ v, P.squaredRemainder b x y v ∂P.curveLaw b := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,slope_def_module]
  let f := (y-x)⁻¹ • (P.rootVector b y - P.rootVector b x)
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f (P.observedTangent hb hx),
    Lp.coeFn_smul (y-x)⁻¹ (P.rootVector b y - P.rootVector b x),
    Lp.coeFn_sub (P.rootVector b y) (P.rootVector b x),
    (P.rootReading_mem b y).coeFn_toLp,(P.rootReading_mem b x).coeFn_toLp,
    (P.slope_mem hb hx).coeFn_toLp] with v hf hg hu hy h₀ ht
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,hf,Pi.sub_apply]
  unfold f
  rw [hg,Pi.smul_apply,hu,Pi.sub_apply]
  unfold rootVector observedTangent
  rw [hy,h₀,ht,smul_eq_mul,squaredRemainder,div_eq_inv_mul]

/-- The derivative in the norm of L²(P_b) of the square root of the
actual observed Radon–Nikodym density, at all x>0 and b>0. -/
theorem Process.observed_root_derivative (P : Process μ ℱ B) (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (P.rootVector b) (P.observedTangent hb hx) x := by
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  have h := (P.curve_dqm_all hb hx).sqrt
  simp only [sqrt_zero] at h
  refine h.congr fun y => ?_
  rw [← P.observed_norm_remainder hb hx y,sqrt_sq (norm_nonneg _)]

assert_kernel_only Process.observed_norm_remainder
assert_kernel_only Process.observed_root_derivative
end TetraStereo.Engine.RingSaddle.Wiener
