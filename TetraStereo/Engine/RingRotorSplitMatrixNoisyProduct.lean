import TetraStereo.Engine.RingRotorSplitCompact
import TetraStereo.Engine.RingRotorSplitAffinityTensor

/-! # Density of a finite independent product with log likelihoods -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.Parallel
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {ι A : Type} [Fintype ι] [MeasurableSpace A]
  {P Q : ι → Measure A} [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]

theorem log_product {u : ι → A → ℝ} (hm : ∀ i, Measurable (u i))
    (he : ∀ i, Q i = (P i).withDensity (fun x => ENNReal.ofReal (Real.exp (u i x)))) :
    Measure.pi Q = (Measure.pi P).withDensity
      (fun z => ENNReal.ofReal (Real.exp (∑ i, u i (z i)))) := by
  classical
  let f (i : ι) (x : A) := Real.exp (u i x)
  have hp (i x) : 0 ≤ f i x := (Real.exp_pos _).le
  have hi (i : ι) : Integrable (f i) (P i) := by
    have hn := measure_ne_top (Q i) univ
    rw [he i,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at hn
    have h := integrable_toReal_of_lintegral_ne_top
      ((hm i).exp.ennreal_ofReal.aemeasurable) hn
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  let F (z : ι → A) := ∏ i, f i (z i)
  have hI : Integrable F (Measure.pi P) := Integrable.fintype_prod hi
  have hP (z) : 0 ≤ F z := Finset.prod_nonneg fun i _ => hp i _
  have ht : (fun z : ι → A => Real.exp (∑ i, u i (z i))) = F :=
    funext fun z => Real.exp_sum _ _
  simp_rw [show ∀ z, Real.exp (∑ i, u i (z i)) = F z from congrFun ht]
  apply Measure.pi_eq
  intro t h
  rw [Affinity.density hI hP (MeasurableSet.univ_pi h),
    ← integral_indicator (MeasurableSet.univ_pi h)]
  have heq : (univ.pi t).indicator F = fun x => ∏ i, (t i).indicator (f i) (x i) := by
    ext x
    simp only [Set.indicator,F,Fintype.prod_ite_zero,Set.mem_univ_pi]
  rw [heq,integral_fintype_prod_eq_prod (fun i => (t i).indicator (f i))]
  simp_rw [integral_indicator (h _)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hp i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Affinity.density (hi i) (hp i) (h i),he i]

assert_kernel_only log_product

end TetraStereo.Engine.RingSaddle.Launch.Parallel
