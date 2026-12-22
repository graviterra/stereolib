import TetraStereo.Engine.RingRotorSplitArcBorel
import TetraStereo.Engine.RingRotorSplitBiasNewLikelihood

/-! # Likelihood ratios at x and twice x reveal the analytic samples -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath Clock
variable {ω : BrownianPath} {x y b : ℝ} {r : ℕ → ℝ}

lemma list_prod (hs : Summable (fun r : switches ω => (r : ℝ)^2)) (hr : Spectrum.Good r)
    (he : range r = switches ω) (hx : 0 < x) :
    HasProd (fun i => rangeFactor x (r i)) (switchLap ω x) := by
  have hh := switch_product hs hx
  generalize switchLap ω x = v at hh ⊢
  rw [← he] at hh
  exact (Equiv.ofInjective r hr.2.1.injective).hasProd_iff.mpr hh

lemma list_double (hs : Summable (fun r : switches ω => (r : ℝ)^2)) (hr : Spectrum.Good r)
    (he : range r = switches ω) (hx : 0 < x) :
    Spectrum.prod r x = ((switchLap ω x / switchLap ω (2*x) : ℝ) : ℂ) := by
  have hp : HasProd (fun i => rangeFactor x (r i) / rangeFactor (2*x) (r i))
      (switchLap ω x / switchLap ω (2*x)) := by
    have ht := list_prod hs hr he hx
    have hv := list_prod hs hr he (show 0 < 2*x by positivity)
    unfold HasProd at ht hv ⊢
    simpa only [Finset.prod_div_distrib] using ht.div hv (switchLap_pos ω _).ne'
  have hq := hp.map Complex.ofRealHom Complex.continuous_ofReal
  have hu (i : ℕ) : rangeFactor x (r i) / rangeFactor (2*x) (r i) = cosh (x*r i) := by
    have hv := hr.1 i
    rw [rangeFactor_of_pos hx hv,rangeFactor_of_pos (by positivity) hv,
        mul_assoc,sinh_two_mul]
    have ht : 0 < sinh (x*r i) := Real.sinh_pos_iff.mpr (by positivity)
    have hc := cosh_pos (x*r i)
    field_simp
  simp only [Function.comp_def,hu,Complex.ofRealHom_eq_coe,Complex.ofReal_cosh,
    Complex.ofReal_mul] at hq
  exact hq.tprod_eq

def ratioValue (ω : BrownianPath) (b x : ℝ) :=
  x/b * exp (-(x-b)*shortfall ω) * (switchLap ω x / switchLap ω b)

lemma ratio_double (hs : Summable (fun r : switches ω => (r : ℝ)^2)) (hr : Spectrum.Good r)
    (he : range r = switches ω) (hb : 0 < b) (hx : 0 < x) :
    ((2*ratioValue ω b x / ratioValue ω b (2*x) : ℝ) : ℂ) =
      Spectrum.curve (shortfall ω) r x := by
  rw [Spectrum.curve,list_double hs hr he hx,← Complex.ofReal_mul,
    ← Complex.ofReal_exp,← Complex.ofReal_mul,Complex.ofReal_inj]
  have h : exp (x * shortfall ω) =
      exp (-(x-b)*shortfall ω)/exp (-(2*x-b)*shortfall ω) := by
    rw [← exp_sub]
    congr 1
    ring
  rw [h,ratioValue,ratioValue]
  have hb' := switchLap_pos ω b
  have hx' := switchLap_pos ω (2*x)
  field_simp

assert_kernel_only ratio_double
end TetraStereo.Engine.RingSaddle.Wiener
