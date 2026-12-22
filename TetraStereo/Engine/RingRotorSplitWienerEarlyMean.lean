import TetraStereo.Engine.RingRotorSplitWienerEarlier

/-!
# Mean and Laplace transform of the earlier extremum
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ}

theorem Process.early_test (H : Process μ ℱ B) {f : ℝ → ℝ} (hm : Measurable f)
    (hb : ∀ t, 0 ≤ t → |f t| ≤ t+1) :
    (∫ ω, f (unitEarlier B ω) ∂μ) = ∫ r in Ioc (0:ℝ) 1, ∫ ω, f (time B r ω) ∂μ := by
  have hv := H.sampleIndependent_meas
  have hh : ∀ᵐ p ∂reference μ, Extrema.Path (track B p.2) :=
    Measure.quasiMeasurePreserving_snd.ae H.path
  have hr : ∀ᵐ p ∂reference μ, p.1 ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hi : Integrable (fun p => f (sampleIndependent B p)) (reference μ) := by
    refine (((H.range_square zero_le_one).1.comp_snd (volume.restrict (Ioc (0:ℝ) 1))).add
      (integrable_const (1:ℝ))).mono' (hm.comp hv).aestronglyMeasurable ?_
    filter_upwards [hh,hr,H.independent_ae] with p hp hx he
    rw [Real.norm_eq_abs,he]
    exact (hb _ (hp.hit_nonneg _)).trans (add_le_add_left (hp.hit_mono hx.2) _)
  have he := H.early_law
  rw [← Measure.map_congr H.independent_ae] at he
  rw [← integral_map H.early_meas hm.aestronglyMeasurable,he,
    integral_map hv.aemeasurable hm.aestronglyMeasurable,integral_prod _ hi]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro r h
  exact integral_congr_ae (H.path.mono fun _ hp => congrArg f (read_independent hp h))

theorem Process.early_duration (H : Process μ ℱ B) :
    (∫ ω, unitEarlier B ω ∂μ) = 1/6 := by
  have he := H.early_test (f := fun t => t) measurable_id' (fun t ht => by
    rw [abs_of_nonneg ht]; linarith)
  have h : (∫ r in Ioc (0:ℝ) 1, ∫ ω, time B r ω ∂μ) =
      ∫ r in Ioc (0:ℝ) 1, r^2/2 :=
    setIntegral_congr_fun measurableSet_Ioc fun _ hr => H.duration hr.1
  rw [he,h,integral_div,← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  norm_num

theorem Process.early_laplace (H : Process μ ℱ B) {s : ℝ} (hs : 0 < s) :
    (∫ ω, exp (-(s*unitEarlier B ω)) ∂μ) =
      ∫ r in Ioc (0:ℝ) 1, 2/(1+cosh (√(2*s)*r)) := by
  have he := H.early_test (f := fun t => exp (-(s*t))) (by fun_prop) (fun t ht => by
    rw [abs_of_pos (exp_pos _)]
    exact (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le ht))).trans
      (le_add_of_nonneg_left ht))
  rw [he]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ hr => H.laplace hr.1 hs

assert_kernel_only Process.early_duration
assert_kernel_only Process.early_laplace
end TetraStereo.Engine.RingSaddle.Wiener
