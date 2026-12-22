import TetraStereo.Engine.RingRotorSplitBiasNewMean

/-! # Mixed tests of the curve and the ultimate-minimum time -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x y z : ℝ} {A : Set BrownianPath}

theorem Process.offset_test (P : Process μ ℱ B) (hx : 0 < x) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hz : 0 < z) (he : z^2 = x^2+2*s) (hA : MeasurableSet[entireCurve] A) :
    (∫ ω in A, exp (-(t*observedOffset ω)) * exp (-(s*minimumTime ω)) ∂P.law x) =
      x/z * ∫ ω in A, exp ((z-x-t)*observedOffset ω) ∂P.law z := by
  have hz' : z = √(x^2+2*s) := by rw [← he,sqrt_sq hz.le]
  rcases hs.eq_or_lt with rfl|hs
  · rw [show z = x by simpa [sqrt_sq hx.le] using hz']
    simp [hx.ne',neg_mul]
  let f := fun ω => exp (-(s*minimumTime ω))
  let g := fun ω => exp (-(t*observedOffset ω))
  have hm : Measurable[entireCurve] g := (measurable_const.mul offset_seen).neg.exp
  have hi : Integrable f (P.law x) :=
    Integrable.of_integral_ne_zero ((P.minimum_transform hx hs).trans_ne (by positivity))
  have hi' : Integrable (g*f) (P.law x) := by
    apply hi.bdd_mul (hm.mono P.whole_sub le_rfl).aestronglyMeasurable (c := 1)
    filter_upwards [P.offset_nonneg hx] with ω hw
    unfold g
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg ht hw)
  have hu := condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable hi' hi
  have hk : Measurable[entireCurve] (fun ω => exp ((z-x-t)*observedOffset ω)) :=
    (measurable_const.mul offset_seen).exp
  change (∫ ω in A, (g*f) ω ∂P.law x) = _
  rw [← setIntegral_condExp P.whole_sub hi' hA,← integral_indicator (P.whole_sub _ hA),
    ← integral_indicator (P.whole_sub _ hA),
    ← P.ratio_change hx hz (hk.indicator hA),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hu,P.minimum_comparison hx hs] with ω hw hh
  by_cases ha : ω ∈ A
  · rw [indicator_of_mem ha,indicator_of_mem ha,hw,Pi.mul_apply]
    unfold f g
    rw [hh,← hz',show (z-x-t)*observedOffset ω =
      -(t*observedOffset ω) + (z-x)*observedOffset ω by ring,exp_add]
    ring
  simp [ha]

def changeTerm (x y u v : ℝ) := y/x * exp (-((y-x)*u+(y^2-x^2)/2*v))

theorem Process.mixed_tilt (P : Process μ ℱ B) (hx : 0 < x) (hy : x ≤ y) (hs : 0 ≤ s)
    (hA : MeasurableSet[entireCurve] A) :
    (∫ ω in A, changeTerm x y (observedOffset ω) (minimumTime ω) *
      exp (-(s*minimumTime ω)) ∂P.law x) =
        ∫ ω in A, exp (-(s*minimumTime ω)) ∂P.law y := by
  have hy' := hx.trans_le hy
  let z := √(y^2+2*s)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z^2 = y^2+2*s := sq_sqrt (by positivity)
  have hs' : 0 ≤ s+(y^2-x^2)/2 := by nlinarith
  have h := P.offset_test hx (sub_nonneg.mpr hy) hs' hz (by linarith) hA
  have h' := P.offset_test hy' (le_refl 0) hs hz hz' hA
  simp only [zero_mul,neg_zero,exp_zero,one_mul,sub_zero] at h'
  rw [h',← show z-x-(y-x) = z-y by ring, show y/z = y/x*(x/z) by field_simp,
    mul_assoc,← h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [changeTerm,mul_assoc,← exp_add,← exp_add]
  congr 2
  ring

assert_kernel_only Process.mixed_tilt
end TetraStereo.Engine.RingSaddle.Wiener
