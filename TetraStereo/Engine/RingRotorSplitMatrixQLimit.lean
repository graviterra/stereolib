import TetraStereo.Engine.RingRotorSplitMatrixQPast
import TetraStereo.Engine.RingRotorSplitMatrixQTight
import Mathlib.Probability.Independence.Integration

/-! # Passing the past-increment factorization to weak limits -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Wiener
namespace Grid

variable {P : ℕ → ProbabilityMeasure (ℚ → ℝ)} {μ : ProbabilityMeasure (ℚ → ℝ)}

theorem eventual_law (hp : Tendsto P atTop (𝓝 μ)) {F : (ℚ → ℝ) → ℝ} (hf : Continuous F)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ᶠ n in atTop, (P n : Measure (ℚ → ℝ)).map F = ν) :
    (μ : Measure (ℚ → ℝ)).map F = ν := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P μ hp hf
  have he : μ.map hf.measurable.aemeasurable =
      (⟨ν,inferInstance⟩ : ProbabilityMeasure ℝ) :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr' (h.mono fun n hn => Subtype.ext hn.symm))
  exact congrArg Subtype.val he

theorem factor {s : ℚ} (hp : Tendsto P atTop (𝓝 μ))
    {F : (ℚ → ℝ) → Iic s → ℝ} {G : (ℚ → ℝ) → ℝ} (hf : Continuous F) (hg : Continuous G)
    (hi : ∀ᶠ n in atTop, IndepFun F G (P n : Measure (ℚ → ℝ))) :
    IndepFun F G (μ : Measure (ℚ → ℝ)) := by
  refine indepFun_of_bcf hf.measurable.aemeasurable hg.measurable.aemeasurable fun f g => ?_
  let X := f.compContinuous ⟨F,hf⟩
  let Y := g.compContinuous ⟨G,hg⟩
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp
  refine tendsto_nhds_unique (h (X*Y)) (((h X).mul (h Y)).congr' ?_)
  filter_upwards [hi] with n hn
  exact ((hn.comp f.continuous.measurable g.continuous.measurable).integral_mul_eq_mul_integral
    X.continuous.aestronglyMeasurable Y.continuous.aestronglyMeasurable).symm

assert_kernel_only eventual_law
assert_kernel_only factor

end Grid
end TetraStereo.Engine.RingSaddle.Wiener
