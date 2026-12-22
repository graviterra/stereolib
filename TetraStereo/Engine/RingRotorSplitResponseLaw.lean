import TetraStereo.Engine.RingRotorSplitWienerSplit

/-!
# Two-atom limits, including threshold tests

The tests need only be continuous at the two atoms. The limiting schedule
event is measured on the common probability space of the coupling.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  {B : ℝ → Ω → ℝ} {c d : ℝ} [IsProbabilityMeasure μ]
variable {G : ℕ → Ω → ℝ} {t : ℝ}

theorem Process.two_atom_test (H : Process μ ℱ B) (hc : 0 < c)
    (hm : ∀ n, Measurable (G n))
    (hG : ∀ᵐ ω ∂μ, Tendsto (fun n => G n ω) atTop
      (𝓝 (1 + (t-1) * Extrema.mark (track B ω) c)))
    {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ} (hb : ∀ x, ‖φ x‖ ≤ M)
    (h₁ : ContinuousAt φ 1) (ht : ContinuousAt φ t) :
    Tendsto (fun n => ∫ ω, φ (G n ω) ∂μ) atTop (𝓝 ((φ 1 + φ t) / 2)) := by
  let U := finishUp B c
  let Y := U.indicator (fun _ => φ t) + Uᶜ.indicator (fun _ => φ 1)
  have hu : MeasurableSet U := H.up_meas c
  have hy : (∫ ω, Y ω ∂μ) = (φ 1 + φ t) / 2 := by
    simp only [Y, Pi.add_apply]
    rw [integral_add ((integrable_const (μ := μ) (φ t)).indicator hu)
      ((integrable_const (μ := μ) (φ 1)).indicator hu.compl),integral_indicator hu,integral_indicator hu.compl,
      setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,(H.half hc).1,(H.half hc).2]
    ring
  rw [← hy]
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (hφ.comp (hm n)).aestronglyMeasurable) (integrable_const _) (fun _ =>
      Eventually.of_forall fun _ => hb _) ?_
  filter_upwards [hG] with ω hw
  rcases Extrema.mark_cases (track B ω) c with h|h
  · simp only [h,mul_zero,add_zero] at hw
    simpa [Y,U,finishUp,indicator,h] using h₁.tendsto.comp hw
  · rw [h,mul_one,show 1 + (t-1) = t by ring] at hw
    simpa [Y,U,finishUp,indicator,h] using ht.tendsto.comp hw

private theorem threshold {y x : ℝ} (hx : x ≠ y) :
    ContinuousAt ((Iic y).indicator (fun _ => (1:ℝ))) x := by
  rcases lt_or_gt_of_ne hx with h|h
  · rw [ContinuousAt,indicator_of_mem (mem_Iic.mpr h.le)]
    apply tendsto_const_nhds.congr'
    filter_upwards [gt_mem_nhds h] with z hz
    exact (indicator_of_mem (mem_Iic.mpr hz.le) (fun _ => (1:ℝ))).symm
  · rw [ContinuousAt,indicator_of_notMem (mt mem_Iic.mp h.not_ge)]
    apply tendsto_const_nhds.congr'
    filter_upwards [lt_mem_nhds h] with z hz
    exact (indicator_of_notMem (mt mem_Iic.mp hz.not_ge) (fun _ => (1:ℝ))).symm

theorem Process.two_atom_cdf (H : Process μ ℱ B) (hc : 0 < c)
    (hm : ∀ n, Measurable (G n))
    (hG : ∀ᵐ ω ∂μ, Tendsto (fun n => G n ω) atTop
      (𝓝 (1 + (t-1) * Extrema.mark (track B ω) c)))
    {y : ℝ} (h₁ : 1 ≠ y) (ht : t ≠ y) :
    Tendsto (fun n => μ.real {ω | G n ω ≤ y}) atTop
      (𝓝 (((if 1 ≤ y then 1 else 0) + (if t ≤ y then 1 else 0) : ℝ) / 2)) := by
  have hi := H.two_atom_test hc hm hG (measurable_const.indicator measurableSet_Iic)
    (M := 1) (by intro x; unfold Set.indicator; split <;> simp) (threshold h₁) (threshold ht)
  have he (n) : (fun ω => (Iic y).indicator (fun _ => (1:ℝ)) (G n ω)) =
      {ω | G n ω ≤ y}.indicator (fun _ => (1:ℝ)) := by
    funext ω
    simp [Set.indicator]
  simp_rw [he] at hi
  simp only [integral_indicator (measurableSet_le (hm _) measurable_const),
    setIntegral_const,smul_eq_mul,mul_one] at hi
  simpa [indicator] using hi

assert_kernel_only Process.two_atom_test
assert_kernel_only Process.two_atom_cdf
end TetraStereo.Engine.RingSaddle.Wiener
