import TetraStereo.KernelOnly
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The sign of a Brownian timing bias

At drift magnitude δ > 0 put r = 2δ. The probability inputs are the two-sided
exit law, unit Lipschitz regularity and endpoint derivative of the stopped
maximum, the stopped likelihood and reflection. We derive the mean, error
probability, and optimality against arbitrary randomized tests.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.SplitTime

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def signError (t : ℝ) := (1 + (t - 1) * exp t) / (exp t - 1) ^ 2

/-- The stopped maximum is bounded by c. The survival probability is the
upper exit probability in the interval with endpoints x-c and x. -/
theorem mean_peak {r c : ℝ} (hr : 0 < r) (hc : 0 < c) {A : Ω → ℝ}
    (ha : Measurable A) (hb : ∀ᵐ ω ∂μ, A ω ∈ Icc (0 : ℝ) c)
    (hexit : ∀ x ∈ Ioc (0 : ℝ) c,
      μ.real {ω | x ≤ A ω} = (exp (r*c) - exp (r*x)) / (exp (r*c) - 1)) :
    (∫ ω, A ω ∂μ) = c * exp (r*c) / (exp (r*c) - 1) - 1 / r := by
  have hi := Integrable.of_bound ha.aestronglyMeasurable c
    (hb.mono fun ω h => by rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
  have hn : exp (r*c) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr hc))).ne'
  rw [hi.integral_eq_integral_Ioc_meas_le (M := c)
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)]
  calc
    _ = ∫ x in Ioc (0 : ℝ) c, (exp (r*c) - exp (r*x)) / (exp (r*c) - 1) :=
      setIntegral_congr_fun measurableSet_Ioc hexit
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hc.le]
      let F := fun x : ℝ => (x * exp (r*c) - exp (r*x)/r) / (exp (r*c) - 1)
      have hF (x : ℝ) :
          HasDerivAt F ((exp (r*c) - exp (r*x)) / (exp (r*c) - 1)) x := by
        have hd := (((hasDerivAt_id' x).mul_const (exp (r*c))).sub
          ((((hasDerivAt_id' x).const_mul r).exp).div_const r)).div_const (exp (r*c) - 1)
        convert hd using 1
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => hF x)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [F, mul_zero, exp_zero, zero_mul]
      apply mul_right_cancel₀ hn
      rw [sub_mul, div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hn, sub_mul, div_mul_cancel₀ _ hn]
      field_simp
      ring

/-- The terminal slope determines the positive-drift error probability.
Differentiation under the integral is justified pathwise by Lipschitz control. -/
theorem sign_error {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    {A : ℝ → Ω → ℝ} {E : Set Ω} (hE : MeasurableSet E)
    (ha : ∀ c > 0, Measurable (A c))
    (hb : ∀ c > 0, ∀ᵐ ω ∂μ, A c ω ∈ Icc (0 : ℝ) c)
    (hexit : ∀ c > 0, ∀ x ∈ Ioc (0 : ℝ) c,
      μ.real {ω | x ≤ A c ω} = (exp (r*c) - exp (r*x)) / (exp (r*c) - 1))
    (hlip : ∀ᵐ ω ∂μ, LipschitzOnWith 1 (fun c => A c ω) (Ioi 0))
    (hslope : ∀ᵐ ω ∂μ, HasDerivAt (fun c => A c ω) (E.indicator (1 : Ω → ℝ) ω) C) :
    μ.real Eᶜ = signError (r*C) := by
  have hn : exp (r*C) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr hC))).ne'
  have he : Measurable (E.indicator (1 : Ω → ℝ)) :=
    (measurable_const (a := (1 : ℝ))).indicator hE
  have hi := Integrable.of_bound (ha C hC).aestronglyMeasurable C
    ((hb C hC).mono fun ω h => by rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
  have hm : ∀ᶠ c in 𝓝 C, AEStronglyMeasurable (A c) μ := by
    filter_upwards [Ioi_mem_nhds hC] with c hc using (ha c hc).aestronglyMeasurable
  have hder := (hasDerivAt_integral_of_dominated_loc_of_lip (F := A)
    (bound := fun _ => (1 : ℝ)) (F' := E.indicator (1 : Ω → ℝ))
    (Ioi_mem_nhds hC) hm hi he.aestronglyMeasurable
    (by simpa using hlip) (integrable_const _) hslope).2
  rw [integral_indicator_one hE] at hder
  have hmean : (fun c : ℝ => ∫ ω, A c ω ∂μ) =ᶠ[𝓝 C]
      (fun c : ℝ => c * exp (r*c) / (exp (r*c) - 1) - 1/r) := by
    filter_upwards [Ioi_mem_nhds hC] with c hc
    exact mean_peak hr hc (ha c hc) (hb c hc) (hexit c hc)
  have hx := ((hasDerivAt_id' C).const_mul r).exp
  have hd := (((hasDerivAt_id' C).mul hx).div (hx.sub_const 1) hn).sub_const (1/r)
  have hprob := hder.unique (hd.congr_of_eventuallyEq hmean)
  simp only [Pi.mul_apply] at hprob
  have hcomp := measureReal_add_measureReal_compl (μ := μ) hE
  rw [probReal_univ] at hcomp
  rw [show μ.real Eᶜ = 1 - μ.real E by linarith only [hcomp], hprob]
  unfold signError
  field_simp
  ring

/-- Average error of a randomized rule p, where p gives the probability of
choosing positive drift from the entire stopped record. -/
def signRisk (μ ν : Measure Ω) (p : Ω → ℝ) :=
  ((∫ ω, 1 - p ω ∂μ) + (∫ ω, p ω ∂ν)) / 2

private theorem rewrite_risk {f p : Ω → ℝ} (hf : Measurable f)
    (hlike : μ = ν.withDensity (fun ω => ENNReal.ofReal (exp (f ω))))
    (hp : Measurable p) (hb : ∀ ω, p ω ∈ Icc (0 : ℝ) 1) :
    Integrable (fun ω => exp (f ω) * (1 - p ω) + p ω) ν ∧
    signRisk μ ν p = (∫ ω, exp (f ω) * (1 - p ω) + p ω ∂ν) / 2 := by
  have ip (ρ : Measure Ω) [IsProbabilityMeasure ρ] : Integrable p ρ :=
    Integrable.of_bound hp.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]
      exact (hb ω).2)
  have fi := hf.exp.ennreal_ofReal
  have hfin : ∀ᵐ ω ∂ν, ENNReal.ofReal (exp (f ω)) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi : Integrable (fun ω => 1 - p ω) μ := (integrable_const 1).sub (ip μ)
  rw [hlike] at hi
  have hx := (integrable_withDensity_iff_integrable_smul' fi hfin).mp hi
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul] at hx
  refine ⟨hx.add (ip ν), ?_⟩
  unfold signRisk
  rw [hlike, integral_withDensity_eq_integral_toReal_smul fi hfin, integral_add hx (ip ν)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

/-- A single bit minimizes average error when the stopped log likelihood
ratio is f. The test may be changed on the tie set. -/
theorem optimal_bit {f p : Ω → ℝ} {E : Set Ω} (hE : MeasurableSet E)
    (hf : Measurable f)
    (hlike : μ = ν.withDensity (fun ω => ENNReal.ofReal (exp (f ω))))
    (hsign : ∀ᵐ ω ∂ν, (ω ∈ E → 0 ≤ f ω) ∧ (ω ∉ E → f ω ≤ 0))
    (hp : Measurable p) (hb : ∀ ω, p ω ∈ Icc (0 : ℝ) 1) :
    signRisk μ ν (E.indicator 1) ≤ signRisk μ ν p := by
  have he : Measurable (E.indicator (1 : Ω → ℝ)) :=
    (measurable_const (a := (1 : ℝ))).indicator hE
  obtain ⟨ie, re⟩ := rewrite_risk hf hlike he (fun ω => by
    by_cases h : ω ∈ E <;> simp [h])
  obtain ⟨ip, rp⟩ := rewrite_risk hf hlike hp hb
  rw [re, rp]
  refine div_le_div_of_nonneg_right (integral_mono_ae ie ip ?_) (by norm_num)
  filter_upwards [hsign] with ω hω
  by_cases h : ω ∈ E
  · simp only [indicator_of_mem h, Pi.one_apply]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr (hω.1 h)))
      (sub_nonneg.mpr (hb ω).2)]
  · simp only [indicator_of_notMem h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (hω.2 h))) (hb ω).1]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Reflection equates the two conditional sign errors. -/
theorem reflected_risk {E : Set Ω} (hE : MeasurableSet E)
    (hreflect : μ.real Eᶜ = ν.real E) :
    signRisk μ ν (E.indicator 1) = μ.real Eᶜ := by
  have he : (fun ω => 1 - E.indicator (1 : Ω → ℝ) ω) = Eᶜ.indicator 1 := by
    ext ω
    by_cases h : ω ∈ E <;> simp [h]
  unfold signRisk
  rw [he, integral_indicator_one hE.compl, integral_indicator_one hE, ← hreflect]
  ring

assert_kernel_only mean_peak
assert_kernel_only sign_error
assert_kernel_only optimal_bit
assert_kernel_only reflected_risk
end TetraStereo.Engine.RingSaddle.SplitTime
