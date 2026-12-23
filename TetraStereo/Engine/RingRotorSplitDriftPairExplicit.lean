import TetraStereo.Engine.RingRotorSplitDriftPairRelative

/-! # Explicit likelihood including the deterministic terminal level -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t c x q : ℝ}


def factorRatio (x y r : ℝ) := rangeFactor y r / rangeFactor x r

def curveRatio (c x y : ℝ) (ω : BrownianPath) :=
  exp ((y-x)*location atTime c ω) * factorRatio x y c *
    ∏' r : Extrema.turns (track atTime ω) 0 c, factorRatio x y r

theorem factorRatio_eq (x y r : ℝ) : factorRatio x y r = shiftFactor x ((y^2-x^2)/2) r := by
  rw [shiftFactor,show x^2+2*((y^2-x^2)/2)=y^2 by ring,sqrt_sq_eq_abs,rangeFactor_abs]
  rfl

variable {y : ℝ}

theorem Process.comparison_explicit (P : Process μ ℱ B) (hc : 0 < c) (hxy : |x| ≤ |y|) :
    comparisonKernel atTime c x y =ᵐ[P.law x] curveRatio c x y := by
  have hs : 0 ≤ (y^2-x^2)/2 :=
    div_nonneg (sub_nonneg.mpr (sq_le_sq.mpr hxy)) (by norm_num)
  filter_upwards [P.shifted_pair_eq hc hs ((y^2-x^2)/2) x] with ω hw
  simp only [comparisonKernel,hw,curveRatio,factorRatio_eq,mul_assoc]

theorem Process.comparison_seen (P : Process μ ℱ B) (hc : 0 < c) (hxy : |x| ≤ |y|) :
    AEStronglyMeasurable[curveData atTime c] (comparisonKernel atTime c x y) (P.law x) := by
  have Q := P.canonical
  have hv : Measurable[Q.history c] (location atTime c) :=
    fun _ h => ⟨Q.value_meas c h,(Q.seen_value (Q.range_stop c)).known (Q.range_stop c) h⟩
  have hs : 0 ≤ (y^2-x^2)/2 :=
    div_nonneg (sub_nonneg.mpr (sq_le_sq.mpr hxy)) (by norm_num)
  obtain ⟨V,hV,he⟩ := Q.read_location hc
  have h' : location atTime c =ᵐ[P.law x] V :=
    P.drift_ae hc.le x (measurableSet_eq_fun hv (hV.mono (Q.data_sub c) le_rfl)) he
  have hm : Measurable[switchData atTime c] (fun ω =>
      exp ((y-x)*V ω) * shiftedPair atTime c ((y^2-x^2)/2) ((y^2-x^2)/2) (x^2/2) ω) :=
    (measurable_const.mul hV).exp.mul (Q.shift_seen hc hs (by positivity) _)
  refine (P.drift_trace hc x hm).congr ?_
  filter_upwards [h'] with ω hw
  rw [comparisonKernel,hw]

theorem Process.curve_density (P : Process μ ℱ B) (hc : 0 < c) (hxy : |x| ≤ |y|) :
    ∃ f : BrownianPath → ℝ, Measurable[curveData atTime c] f ∧
      f =ᵐ[P.law x] curveRatio c x y ∧ (∀ᵐ ω ∂P.law x, 0 < f ω) ∧
      Integrable f (P.law x) ∧
      ∀ A, MeasurableSet[curveData atTime c] A → (P.law y).real A = ∫ ω in A, f ω ∂P.law x := by
  obtain ⟨f,hf,he⟩ := P.comparison_seen hc hxy
  have ht (A) (ha : MeasurableSet[curveData atTime c] A) :
      (P.law y).real A = ∫ ω in A, f ω ∂P.law x :=
    (P.comparison_mass hc hxy ha).trans (integral_congr_ae (ae_restrict_of_ae he))
  refine ⟨f,hf.measurable,he.symm.trans (P.comparison_explicit hc hxy),?_,?_,ht⟩
  · filter_upwards [he] with ω hw
    rw [← hw,comparisonKernel,shiftedPair,delayRatio,earlyRatio]
    have hs : 0 ≤ (y^2-x^2)/2 :=
      div_nonneg (sub_nonneg.mpr (sq_le_sq.mpr hxy)) (by norm_num)
    exact mul_pos (exp_pos _) (mul_pos (div_pos (prior_pos ..) (prior_pos ..))
      (div_pos (legKernel_pos hc (add_nonneg hs (by positivity))) (legKernel_pos hc (by positivity))))
  · by_contra h
    have h' := ht univ MeasurableSet.univ
    simp [integral_undef h] at h'

assert_kernel_only Process.curve_density
end TetraStereo.Engine.RingSaddle.Wiener
