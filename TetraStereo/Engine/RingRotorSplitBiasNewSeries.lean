import TetraStereo.Engine.RingRotorSplitBiasNewExponential

/-! # Summability and Laplace transform of independent exponential clocks -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
namespace ExponentialStream
variable {ι : Type*} {a : ι → ℝ}

theorem coord_positive (i : ι) : ∀ᵐ z ∂law ι, 0 ≤ z i := by
  have h := unit_positive
  rw [← coord i] at h
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h

theorem coord_mean (i : ι) (ha : 0 ≤ a i) :
    (∫⁻ z, ENNReal.ofReal (a i * z i) ∂law ι) = ENNReal.ofReal (a i) := by
  have h := unit_mean
  rw [← coord i,lintegral_map (show Measurable (fun u : ℝ => ENNReal.ofReal u) by fun_prop)
    (measurable_pi_apply i)] at h
  simp_rw [ENNReal.ofReal_mul ha]
  rw [lintegral_const_mul _ (measurable_pi_apply i).ennreal_ofReal,h,mul_one]

theorem coord_laplace (i : ι) (ha : 0 ≤ a i) (hs : 0 < s) :
    (∫ z, exp (-(s*(a i * z i))) ∂law ι) = (1+s*a i)⁻¹ := by
  have h := unit_laplace (mul_nonneg hs.le ha)
  rw [← coord i,integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)] at h
  simpa only [mul_assoc] using h

theorem finite_laplace (F : Finset ι) (ha : ∀ i, 0 ≤ a i) (hs : 0 < s) :
    (∫ z, exp (-(s*∑ i ∈ F, a i * z i)) ∂law ι) =
      ∏ i ∈ F, (1+s*a i)⁻¹ := by
  have h := ((independent ι).precomp (Subtype.val_injective (p := fun i => i ∈ F))).integral_fun_prod_comp
    (f := fun (i : F) (u : ℝ) => exp (-(s*(a i * u))))
    (fun i => (measurable_pi_apply i.val).aemeasurable) (fun i => by fun_prop)
  simp only [coord_laplace _ (ha _) hs] at h
  simp_rw [Finset.mul_sum,← Finset.sum_neg_distrib,Real.exp_sum,← Finset.prod_coe_sort F]
  exact h

variable [Countable ι]

theorem stream_sum (ha : ∀ i, 0 ≤ a i) (h : Summable a) :
    ∀ᵐ z ∂law ι, Summable (fun i => a i * z i) := by
  have hm (i) : AEMeasurable (fun z => ENNReal.ofReal (a i * z i)) (law ι) := (measurable_const.mul (measurable_pi_apply i)).ennreal_ofReal.aemeasurable
  have hh : (∫⁻ z, ∑' i, ENNReal.ofReal (a i * z i) ∂law ι) ≠ ⊤ := by
    rw [lintegral_tsum hm]
    simp_rw [coord_mean _ (ha _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg ha h]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) hh,
    ae_all_iff.mpr (fun i : ι => coord_positive i)] with z hz hp
  have he := ENNReal.summable_toReal hz.ne
  simpa only [ENNReal.toReal_ofReal (mul_nonneg (ha _) (hp _))] using he

def arrival (a : ι → ℝ) (z : ι → ℝ) := ∑' i, a i * z i

theorem arrival_laplace (ha : ∀ i, 0 ≤ a i) (h : Summable a) (hs : 0 < s) :
    (∫ z, exp (-(s*arrival a z)) ∂law ι) = lap a s := by
  have hp := (log_sum ha h hs).hasSum.neg.rexp
  have he (i) : exp (-log (1+s*a i)) = (1+s*a i)⁻¹ := by
    rw [exp_neg,exp_log (by have := ha i; positivity)]
  simp only [Function.comp_def,he] at hp
  let F := fun (U : Finset ι) (z : ι → ℝ) => exp (-(s*∑ i ∈ U, a i * z i))
  have hi : Tendsto (fun U => ∫ z, F U z ∂law ι) atTop
      (𝓝 (∫ z, exp (-(s*arrival a z)) ∂law ι)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun _ => by apply Measurable.aestronglyMeasurable; unfold F; fun_prop
    · refine Eventually.of_forall fun U => ?_
      filter_upwards [ae_all_iff.mpr (fun i : ι => coord_positive i)] with z hz
      unfold F
      rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hs.le
        (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hz i)))
    · exact integrable_const _
    · filter_upwards [stream_sum ha h] with z hz
      exact (((show Tendsto (fun U : Finset ι => ∑ i ∈ U, a i * z i) atTop (𝓝 (arrival a z)) from hz.hasSum).const_mul s).neg).rexp
  exact tendsto_nhds_unique (hi.congr' (Eventually.of_forall fun U => finite_laplace U ha hs)) hp

assert_kernel_only stream_sum
assert_kernel_only arrival_laplace
end ExponentialStream
end TetraStereo.Engine.RingSaddle.Wiener
