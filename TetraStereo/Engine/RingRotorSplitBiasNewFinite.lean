import TetraStereo.Engine.RingRotorSplitBiasNewNormalized
import TetraStereo.Engine.RingRotorSplitBiasNewSign

/-! # Bounds on probabilities of events in a finite window of the range curve -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c x y z : ℝ} {A : Set BrownianPath}

def scaled (c x : ℝ) (ω : BrownianPath) :=
  likelihoodScale c (location atTime c ω) (rates 0 (ranges atTime c) ω) x

theorem Process.scaled_mass (P : Process μ ℱ B) (hc : 0 < c) (hx : 0 < x)
    (hA : MeasurableSet[curveData atTime c] A) :
    (∫ ω in A, scaled c x ω ∂P.law 0) = (P.law x).real A / x := by
  have Q := P.canonical
  rw [measureReal_def,P.drift_stopped hc.le (Q.curve_le_history c _ hA),
    ← measureReal_def,Q.tilt_real hc.le,Q.curve_tilt hc hx.ne' _ hA,← integral_div]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [Q.lap_completion hc] with ω hw
  rw [scaled,likelihoodScale_eq hx hc,hw _ (by positivity),show 2*(x^2/2) = x^2 by ring,
    sqrt_sq_eq_abs,abs_of_pos hx]

theorem Process.scaled_i (P : Process μ ℱ B) (hc : 0 < c) (hx : 0 < x) :
    Integrable (scaled c x) (P.law 0) := by
  have h := P.scaled_mass hc hx MeasurableSet.univ
  rw [probReal_univ,setIntegral_univ] at h
  exact Integrable.of_integral_ne_zero (h.trans_ne (by positivity))

theorem Process.scaled_anti (P : Process μ ℱ B) (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y)
    (hA : MeasurableSet[curveData atTime c] A) :
    (P.law y).real A / y ≤ (P.law x).real A / x := by
  have Q := P.canonical
  have hy := hx.trans_le hxy
  rw [← P.scaled_mass hc hx hA,← P.scaled_mass hc hy hA]
  apply integral_mono_ae (P.scaled_i hc hy).integrableOn (P.scaled_i hc hx).integrableOn
  apply ae_restrict_of_ae
  filter_upwards [Q.summable_turns hc] with ω hw
  exact likelihoodScale_anti (modes_pos _) (modes_sum (prepend_sum 0 hw.hasSum)).summable
    hx hxy hc ((le_abs_self _).trans (Q.value_bound hc.le ω))

private theorem scaled_le (r : ℝ) {a b m : ℝ}
    (ha : 0 < a) (h : m^2 ≤ a*b) : 2*r*m ≤ a + r^2*b := by
  apply le_of_mul_le_mul_left _ ha
  nlinarith only [sq_nonneg (a-r*m),mul_le_mul_of_nonneg_left h (sq_nonneg r)]

theorem Process.scaled_mid (P : Process μ ℱ B) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (he : 2*z^2 = x^2+y^2)
    (hA : MeasurableSet[curveData atTime c] A) (r : ℝ) :
    2*r*((P.law z).real A / z) ≤ (P.law x).real A / x + r^2 * (1/y) := by
  have Q := P.canonical
  have hb : (P.law y).real A / y ≤ 1/y :=
    div_le_div_of_nonneg_right measureReal_le_one hy.le
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (sq_nonneg r)))
  rw [← P.scaled_mass hc hx hA, ← P.scaled_mass hc hy hA,← P.scaled_mass hc hz hA,
    ← integral_const_mul,← integral_const_mul,
    ← integral_add (P.scaled_i hc hx).integrableOn ((P.scaled_i hc hy).const_mul _).integrableOn]
  apply integral_mono_ae ((P.scaled_i hc hz).const_mul _).integrableOn
    ((P.scaled_i hc hx).add ((P.scaled_i hc hy).const_mul _)).integrableOn
  apply ae_restrict_of_ae
  filter_upwards [Q.summable_turns hc] with ω hw
  exact scaled_le r (likelihoodScale_pos hx hc _ _) (likelihoodScale_mid
    (modes_pos _) (modes_sum (prepend_sum 0 hw.hasSum)).summable hx hy hz he hc
    ((le_abs_self _).trans (Q.value_bound hc.le ω)))

assert_kernel_only Process.scaled_mid
assert_kernel_only Process.scaled_anti
end TetraStereo.Engine.RingSaddle.Wiener
