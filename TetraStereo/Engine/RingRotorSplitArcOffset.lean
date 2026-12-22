import TetraStereo.Engine.RingRotorSplitArcFormula
import Mathlib.Probability.ConditionalProbability

/-! # Exact law of a retained crossing in the local limiting model -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Spectral.Arc
open Real MeasureTheory ProbabilityTheory Set Filter Launch

def kept := {z : ℝ × ℝ | z.1*z.2 < 0}
def shift (z : ℝ × ℝ) := log |z.1/z.2|

@[fun_prop] lemma measurable_shift : Measurable shift := by unfold shift; fun_prop

lemma measurable_kept : MeasurableSet kept :=
  measurableSet_lt (measurable_fst.mul measurable_snd) measurable_const

theorem half : plane.real kept = 1/2 := by
  have he : kept = flip 0 (π/2) := by ext; simp [kept, flip, ray]
  rw [he, ← risk, angle_formula (by positivity) (by linarith [pi_pos])]
  have hp := pi_pos
  field_simp

private theorem char {x y t : ℝ} (hy : y ≠ 0) :
    (x*y < 0 ∧ log |x/y| < t) ↔ x*(x+exp t*y) < 0 := by
  let r := x/y
  have hx : x = r*y := (div_mul_cancel₀ x hy).symm
  have hu : x*y = r*y^2 := by nth_rw 1 [hx]; ring
  have hv : x*(x+exp t*y) = (r*(r+exp t))*y^2 := by rw [hx]; ring
  have hg (a : ℝ) : a*y^2 < 0 ↔ a < 0 := by
    simpa using (mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero hy) (b := a) (c := 0))
  rw [hu, hv, hg, hg]
  change (r < 0 ∧ log |r| < t) ↔ r*(r+exp t) < 0
  have ht := exp_pos t
  by_cases hr : r < 0
  · rw [and_iff_right hr, abs_of_neg hr, log_lt_iff_lt_exp (neg_pos.mpr hr), mul_neg_iff]
    constructor
    · intro h; exact Or.inr ⟨hr,by linarith⟩
    · rintro (⟨h,_⟩|⟨_,h⟩) <;> linarith
  · simp only [hr, false_and, false_iff, not_lt]
    exact mul_nonneg (le_of_not_gt hr) (by linarith)

theorem early (t : ℝ) :
    plane.real (kept ∩ {z | shift z < t}) = arctan (exp t) / π := by
  have he : (kept ∩ {z | shift z < t} : Set (ℝ × ℝ)) =ᵐ[plane] flip 0 (arctan (exp t)) := by
    filter_upwards [nonzero (π/2)] with z hz
    simp only [ray, cos_pi_div_two, sin_pi_div_two, zero_mul, one_mul, zero_add] at hz
    apply propext
    change (z.1*z.2 < 0 ∧ log |z.1/z.2| < t) ↔ ray 0 z * ray (arctan (exp t)) z < 0
    rw [char hz]
    simp only [ray, cos_zero, sin_zero, one_mul, zero_mul, add_zero, cos_arctan, sin_arctan]
    have hp : 0 < √(1 + exp t ^ 2) := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, ← add_div, ← mul_div_assoc,
        div_neg_iff]
    simp [hp, not_lt.mpr hp.le]
  exact (measureReal_congr he).trans
    (angle_formula (arctan_pos.mpr (exp_pos t)).le (by linarith [arctan_lt_pi_div_two (exp t),pi_pos]))

def offsetCDF (t : ℝ) := (ProbabilityTheory.cond plane kept).real {z | shift z < t}

theorem offset_cdf (t : ℝ) : offsetCDF t = 2 * arctan (exp t) / π := by
  unfold offsetCDF
  rw [measureReal_def, cond_apply measurable_kept, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, half, early]
  ring

theorem offset_density (t : ℝ) : HasDerivAt offsetCDF (1/(π * cosh t)) t := by
  rw [show offsetCDF = fun x => 2 * arctan (exp x) / π from funext offset_cdf]
  convert (((Real.hasDerivAt_exp t).arctan.const_mul 2).div_const π) using 1
  have hp := pi_pos
  have he := exp_pos t
  rw [cosh_eq, exp_neg]
  field_simp
  ring

theorem retained (z : ℝ × ℝ) (hz : z ∈ kept) (x : ℝ) :
    Profile.rotation z.1 z.2 x = 0 ↔ x = shift z := by
  change z.1*z.2 < 0 at hz
  have hy : z.2 ≠ 0 := by intro h; rw [h, mul_zero] at hz; exact lt_irrefl _ hz
  apply Profile.crossing hy
  rw [div_neg_iff]
  exact mul_neg_iff.mp hz

assert_kernel_only half
assert_kernel_only offset_cdf
assert_kernel_only offset_density
assert_kernel_only retained
end TetraStereo.Engine.RingSaddle.Spectral.Arc
