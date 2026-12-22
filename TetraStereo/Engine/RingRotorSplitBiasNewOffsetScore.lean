import TetraStereo.Engine.RingRotorSplitBiasNewOffsetMoments

/-! # Fisher information in the observed terminal offset -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x z : ℝ}

theorem offset_derivative (hx : 0 < x) (hz : 0 ≤ z) :
    HasDerivAt (fun u => log (exponentialPDFReal (2*u) z)) (1/x - 2*z) x := by
  have he (u : ℝ) : exponentialPDFReal (2*u) z = 2*u*exp (-(2*u*z)) := by
    simp [exponentialPDFReal,gammaPDFReal,hz]
  simp_rw [he]
  have h := (hasDerivAt_id' x).const_mul 2
  convert (h.mul (h.mul_const z).neg.exp).log
    (show 2*x * exp (-(2*x*z)) ≠ 0 by positivity) using 1
  simp only [Pi.mul_apply,Pi.neg_apply]
  field_simp
  ring

theorem Process.offset_fisher (P : Process μ ℱ B) (hx : 0 < x) :
    (∫ z, (deriv (fun u => log (exponentialPDFReal (2*u) z)) x)^2
      ∂(P.law x).map observedOffset) = 1/x^2 := by
  let ν := (P.law x).map observedOffset
  have hm := offset_seen.mono P.whole_sub le_rfl
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hz : ∀ᵐ z ∂ν, 0 ≤ z := by
    rw [show ν = (P.law x).map observedOffset from rfl,
      ae_map_iff hm.aemeasurable (show MeasurableSet {z : ℝ | 0 ≤ z} from measurableSet_Ici)]
    exact P.offset_nonneg hx
  have he : (∫ z, z ∂ν) = 1/(2*x) := by
    simpa [ν] using P.offset_moment hx 1
  have he' : (∫ z, z^2 ∂ν) = 2/(2*x)^2 := by
    simpa [ν,Nat.factorial] using P.offset_moment hx 2
  have hi : Integrable (fun z => z) ν :=
    Integrable.of_integral_ne_zero (he.trans_ne (by positivity))
  have hi' : Integrable (fun z => z^2) ν :=
    Integrable.of_integral_ne_zero (he'.trans_ne (by positivity))
  refine Eq.trans (b := ∫ z, (1/x)^2 - (4/x)*z + 4*z^2 ∂ν) (integral_congr_ae ?_) ?_
  · filter_upwards [hz] with z hw
    rw [(offset_derivative hx hw).deriv]
    ring
  have hi0 : Integrable (fun z => (1/x)^2 - (4/x)*z) ν :=
    (integrable_const _).sub (hi.const_mul _)
  rw [integral_add hi0 (hi'.const_mul _),
    integral_sub (integrable_const _) (hi.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,he,he']
  field_simp
  ring

assert_kernel_only offset_derivative
assert_kernel_only Process.offset_fisher
end TetraStereo.Engine.RingSaddle.Wiener
