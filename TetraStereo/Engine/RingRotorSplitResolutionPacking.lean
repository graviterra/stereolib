import TetraStereo.Engine.RingRotorSplitResolutionBound
import TetraStereo.Engine.RingRotorSplitMissingModel

/-! # Domination survives every randomized simulation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} [IsProbabilityMeasure μ]

abbrev RangeData := Ioi (0:ℝ) → ℝ

theorem Process.simulation_bound (P : Process μ ℱ B)
    {δ : ℝ} (hδ : δ ∈ Icc (1:ℝ) 2)
    {Y : Type*} [MeasurableSpace Y] (K : Kernel RangeData Y) [IsMarkovKernel K]
    {E : Set Y} (hE : MeasurableSet E) :
    (K ∘ₘ P.curveLaw δ).real E ≤ 2 * (K ∘ₘ P.curveLaw 1).real E := by
  have h : P.curveLaw δ ≤ (2 : ℝ≥0∞) • P.curveLaw 1 := by
    apply Measure.le_intro
    intro A hA _
    have he : (P.curveLaw δ).real A ≤ 2 * (P.curveLaw 1).real A := by
      simpa using (P.upper_bound one_pos hδ.1 hA).trans
        (mul_le_mul_of_nonneg_right hδ.2 measureReal_nonneg)
    have he' := ENNReal.ofReal_le_ofReal he
    rw [ENNReal.ofReal_mul (by norm_num),ofReal_measureReal,ofReal_measureReal] at he'
    simpa using he'
  have h' : (K ∘ₘ P.curveLaw δ) E ≤ ((2 : ℝ≥0∞) • (K ∘ₘ P.curveLaw 1)) E := by
    rw [← Measure.comp_smul,Measure.bind_apply hE K.aemeasurable,Measure.bind_apply hE K.aemeasurable]
    exact lintegral_mono' h (le_refl _)
  rw [Measure.smul_apply,smul_eq_mul] at h'
  have he := ENNReal.toReal_mono (by finiteness) h'
  simpa [measureReal_def,ENNReal.toReal_mul] using he

/-- No simulator can assign large probabilities to many mutually
exclusive reports, even when the drift varies for each report. -/
theorem Process.packing (P : Process μ ℱ B)
    {Y : Type*} [MeasurableSpace Y] (K : Kernel RangeData Y) [IsMarkovKernel K]
    {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ∈ Icc (1:ℝ) 2)
    (E : Fin n → Set Y) (hE : ∀ i, MeasurableSet (E i))
    (hp : Pairwise fun i j => Disjoint (E i) (E j)) :
    ∑ i, (K ∘ₘ P.curveLaw (d i)).real (E i) ≤ 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => P.simulation_bound (hd i) K (hE i))
  rw [← Finset.mul_sum,← measureReal_iUnion_fintype hp hE] at h
  exact h.trans (mul_le_of_le_one_right (by norm_num) measureReal_le_one)

assert_kernel_only Process.simulation_bound
assert_kernel_only Process.packing
end TetraStereo.Engine.RingSaddle.Wiener
